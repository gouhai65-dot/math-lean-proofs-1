"""Compile a matched pair per paper using XeLaTeX or Tectonic (Python 3.11+)."""
import argparse
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
import urllib.request

BASE = Path(__file__).resolve().parents[1]
PAPERS = BASE / "papers"
REV = "9b0f1436e455d902de067a2501422e5dc71ad16b"
FONTS = {
    "NotoSerifCJKsc-Regular.otf": "2a2eae2628df83556c54018c41e20fa532c1b862c5256ae8b3f23feb918d12ca",
    "NotoSerifCJKsc-Bold.otf": "8af07d4b6c2e82bcc72a30e066eaf295f11b9424f4aad2eaa9fe0e9c3b38fc73",
    "LICENSE": "6a73f9541c2de74158c0e7cf6b0a58ef774f5a780bf191f2d7ec9cc53efe2bf2",
}
FATAL = re.compile(r"^!|Overfull \\[hv]box|Missing character|undefined references|"
                   r"undefined citations|Font shape .*undefined|multiply defined|"
                   r"Label\(s\) may have changed|Rerun to get|Token not allowed in a PDF string", re.I)


def check_fonts(folder, offline):
    folder.mkdir(parents=True, exist_ok=True)
    for name, sha in FONTS.items():
        path = folder/name
        if not path.exists():
            if offline:
                raise FileNotFoundError(name)
            rel = name if name == "LICENSE" else "OTF/SimplifiedChinese/"+name
            with urllib.request.urlopen(f"https://raw.githubusercontent.com/notofonts/noto-cjk/{REV}/Serif/{rel}",
                                        timeout=180) as f:
                content = f.read()
            if sha256(content).hexdigest() != sha:
                raise RuntimeError("Font integrity failure: "+name)
            path.write_bytes(content)
        if sha256(path.read_bytes()).hexdigest() != sha:
            raise RuntimeError("Unexpected font file: "+name)


def build(a, name, lang, dest):
    src = PAPERS/name
    dest.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=a.work) as temp:
        stage = Path(temp).resolve()
        for f in [PAPERS/"layout.inc", src/(lang+".tex"), *src.glob("*.inc"),
                  *src.glob("*.png"), *src.glob("*.sty")]:
            shutil.copyfile(f, stage/f.name)
        if lang == "zh":
            for filename in FONTS:
                if filename.endswith(".otf"):
                    shutil.copyfile(a.font_dir/filename, stage/filename)
        cmd = [a.engine]
        if a.engine == "tectonic":
            if a.bundle:
                cmd.extend(["-C", "-b", os.path.relpath(a.bundle, stage)])
            cmd += ["--keep-logs", lang+".tex"]
            repeat = 1
        else:
            cmd += ["-halt-on-error", "-interaction=nonstopmode", "-no-shell-escape", lang+".tex"]
            repeat = 3
        tag = name+"-"+lang
        details = []
        for _ in range(repeat):
            p = subprocess.run(cmd, cwd=stage, capture_output=True, encoding="utf-8", errors="replace")
            details += [p.stdout, p.stderr]
            if p.returncode:
                break
        log = stage/(lang+".log")
        final_log = log.read_text(encoding="utf-8", errors="replace") if log.is_file() else ""
        if a.logs:
            a.logs.mkdir(parents=True, exist_ok=True)
            (a.logs/(tag+".log")).write_text(final_log, encoding="utf-8")
            (a.logs/(tag+".txt")).write_text("\n".join(details), encoding="utf-8")
        if p.returncode or not final_log:
            print("\n".join(details)[-3200:])
            raise RuntimeError("Compilation failed: "+tag)
        errors = [line for line in final_log.splitlines() if FATAL.search(line)]
        if errors:
            raise RuntimeError(tag+"\n"+"\n".join(errors))
        pdf = stage/(lang+".pdf")
        if not pdf.read_bytes().startswith(b"%PDF-"):
            raise ValueError(tag)
        shutil.copyfile(pdf, dest/pdf.name)
        print(f"{tag}  {sha256(pdf.read_bytes()).hexdigest()}", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("names", nargs="*")
    p.add_argument("--engine", choices=["xelatex", "tectonic"], default="xelatex")
    p.add_argument("--bundle", type=Path, help="Optional local Tectonic bundle")
    p.add_argument("--font-dir", type=Path, default=BASE/"build"/"fonts")
    p.add_argument("--work", type=Path, default=BASE/"build"/"work")
    p.add_argument("--out", type=Path, default=BASE/"build"/"papers")
    p.add_argument("--logs", type=Path)
    p.add_argument("--lang", choices=["en", "zh", "both"], default="both")
    p.add_argument("--offline", action="store_true",
                   help="Disable font downloads. Tectonic also requires --bundle.")
    a = p.parse_args()
    if a.engine == "tectonic" and a.offline and not a.bundle:
        p.error("Specify the cached Tectonic bundle with --bundle")
    a.work.mkdir(parents=True, exist_ok=True)
    if a.lang != "en":
        check_fonts(a.font_dir, a.offline)
    titles = sorted(d.parent.name for d in PAPERS.glob("*/article.inc"))
    if not titles or set(a.names) - set(titles):
        p.error(f"Choose from {titles}")
    for name in a.names or titles:
        for lang in (["en", "zh"] if a.lang == "both" else [a.lang]):
            build(a, name, lang, a.out/name)


if __name__ == "__main__":
    main()
