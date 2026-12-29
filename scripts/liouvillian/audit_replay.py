"""Audit the compiled 4.34.1 replay. See README.md for build and trust boundaries."""

import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import convert
from prepare import check, closure, sha

HERE = Path(__file__).resolve().parent
UPSTREAM = "OAI.NumberTheory.Transcendence.schanuel"
STANDARD = frozenset({"propext", "Quot.sound", "Classical.choice"})
LINE = re.compile(
    r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
SLICE = re.compile(r"^#print axioms (\S+)$", re.M)


def run(args, root):
    p = subprocess.run(args, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    data = p.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n")
    if p.returncode:
        print('\n'.join(t for t in data.splitlines() if 'depends on axioms:' not in t)[:3000])
        raise SystemExit(p.returncode)
    return data


def report(project, library, log=None):
    reference = json.loads((HERE / "inputs.json").read_bytes())
    _, reduced = closure(project)
    check(reduced == reference["reduced"], "Upstream source closure changed")
    version = run(["lake", "env", "lean", "--version"], project)
    check("Lean (version 4.34.1," in version, version)
    print(version.strip(), flush=True)

    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        convert.generate(library, work)
        paths = sorted(p.relative_to(work) for p in work.rglob("*.lean"))
        check((work / "Unconditional.lean").is_file(), "Missing wrapper")
        for rel in paths:
            check((work / rel).read_bytes() == (project / rel).read_bytes(),
                  f"Generated source mismatch: {rel}")
        check(sorted(p.relative_to(project) for p in (project / "Schanuel").rglob("*.lean"))
              == [p for p in paths if p.parent.name == "Schanuel"], "Module set changed")
        manifest = "".join(f"{sha((work / p).read_bytes())}  {p.as_posix()}\n" for p in paths)
        local = SLICE.findall((work / "Audit.lean").read_text(encoding="utf-8"))
        wrappers = ["VerifiedComplex." + name for name in re.findall(
            r"^theorem (\S+)", (work / "Unconditional.lean").read_text(encoding="utf-8"), re.M)]
        names = [UPSTREAM] + wrappers + local
        check(len(set(names)) == len(names) and wrappers and local, "Invalid declaration list")
        witness = work / "CheckReplay.lean"
        witness.write_bytes(("import Unconditional\n\n" +
                             "".join(f"#print axioms {n}\n" for n in names)).encode())
        output = run(["lake", "env", "lean", str(witness)], project)
    if log is not None:
        log.write_bytes(output.encode())
    matches = LINE.findall(output)
    check([name for name, _ in matches] == names, "Missing, extra or out-of-order reports")
    table = {}
    for name, axioms in matches:
        used = sorted(a.strip() for a in axioms.split(",") if a.strip())
        check(set(used) <= STANDARD, (name, used))
        table[name] = used
    print("Checked", len(local), "local declarations,", len(wrappers),
          "closed wrappers and the upstream theorem.")
    return dict(toolchain="v4.34.1", upstream=UPSTREAM, source_closure=reduced["sha256"],
                inputs_sha256=sha((HERE / "inputs.json").read_bytes()),
                local_sources_sha256=sha(manifest.encode()),
                module_count=sum(p.parent.name == "Schanuel" for p in paths),
                local_count=len(local), wrappers=wrappers, axioms=table)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("project", type=Path, help="Compiled 4.34.1 lean/ project from prepare.py")
    ap.add_argument("library", type=Path, help="This repository's lean/ directory")
    ap.add_argument("--log", type=Path, help="Save the raw Lean reports")
    ap.add_argument("--record", type=Path, help="Write a new reference instead of comparing")
    args = ap.parse_args()
    result = report(args.project.resolve(strict=True), args.library.resolve(strict=True), args.log)
    if args.record:
        args.record.write_bytes((json.dumps(result, indent=2, sort_keys=True) + "\n").encode())
    else:
        check(result == json.loads((HERE / "replay.json").read_bytes()), "Replay report mismatch")
        print("Matched the published declarations and axiom lists.")


if __name__ == "__main__":
    main()
