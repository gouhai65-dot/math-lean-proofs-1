"""Generate the 4.34.1 replay copies. No third-party sources are vendored."""
from pathlib import Path
import re
import sys

PREFIX = "ExactResults.Liouvillian"


def normalize(source: str, module: str) -> str:
    """Invert the public edition's mechanical namespace partition."""
    source = re.sub(r"^((?:public )?import )ExactResults\.Liouvillian", r"\g<1>Schanuel.",
                    source, flags=re.M)
    source = re.sub(r"^open ExactResults\.Liouvillian\w+\n", "", source, flags=re.M)
    source = source.replace("\nnamespace " + PREFIX + module + "\n", "\nnamespace Liouvillian\n")
    return source.replace("\nend " + PREFIX + module + "\n", "\nend Liouvillian\n")


def adapt(source: str) -> str:
    replacements = [
        ("Complex.exp_natCast_mul", "Complex.exp_nat_mul"),
        ("Complex.exp_intCast_mul", "Complex.exp_int_mul"),
        ("(mk_lt_aleph0 α)", "(mk_lt_aleph0 (α := α))"),
        ("mk_lt_aleph0 ι", "mk_lt_aleph0 (α := ι)"),
        (".exists_ne_zero_dvd", ".exists_nonzero_dvd"),
        ("eventually_atTop_not_isRoot hp", "eventually_atTop_not_isRoot p hp"),
        ("div_tendsto_atTop_zero_of_degree_lt (degree_mod_lt p hq)",
         "div_tendsto_atTop_zero_of_degree_lt (p % q) q (degree_mod_lt p hq)"),
        ("tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc",
         "tendsto_atTop_of_leadingCoeff_nonneg (D.map F) hdeg hlc"),
    ]
    for old, new in replacements:
        source = source.replace(old, new)
    return source

def put(p: Path, data: str) -> None:
    raw = data.encode("utf-8")
    if not p.is_file() or p.read_bytes() != raw:
        p.write_bytes(raw)


def generate(root: Path, out: Path) -> None:
    dst = out / "Schanuel"
    dst.mkdir(exist_ok=True)
    if (root / "Schanuel").is_dir():
        files = {p.stem:p for p in sorted((root / "Schanuel").glob("*.lean"))}
    else:
        files = {p.stem.removeprefix("Liouvillian"):p
                 for p in sorted((root / "ExactResults").glob("Liouvillian*.lean"))}
    if not files or any(not re.fullmatch(r"\w+", k) for k in files):
        raise ValueError("No usable Lean modules")
    log = "import Schanuel\n\n"
    for name, src in files.items():
        txt = adapt(normalize(src.read_text(encoding="utf-8"), name))
        put(dst / (name+".lean"), txt)
        for n in re.findall(r"^(?:theorem|lemma|instance) ([^\s:]+)", txt, re.M):
            log += f"#print axioms Liouvillian.{n}\n"
    put(out / "Schanuel.lean", "module\n\n" +
        "".join(f"public import Schanuel.{m}\n" for m in sorted(files)))
    put(out / "Audit.lean", log)
    wrapper = Path(__file__).with_name("Unconditional.lean")
    if wrapper.exists():
        put(out / wrapper.name, wrapper.read_text(encoding="utf-8"))


if __name__ == "__main__":
    generate(Path(sys.argv[1]), Path(sys.argv[2]))
