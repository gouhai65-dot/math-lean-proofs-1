"""Reproduce the import split of the complex Schanuel proof in an empty directory.

Only files reachable from the named theorem are read from the fixed upstream
sources. No supplied Lean or third-party script is executed here. Git applies
the SHA-256 pinned patch to fresh copies using the four exclusions listed below.
Use Python 3.11 or later. See README.md for optional build instructions.
"""
from __future__ import annotations

import argparse
from hashlib import sha256, sha1
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
OAI = "0a7d702ba75db81ba09de7600adeefcd637588c1"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
PATCH = "57ed3c86b72d2ac936582f4b25c028009759746d105ca03487007352c8508093"
PATCH_URL = ("https://gist.githubusercontent.com/roy7/65a2ec6d840f743c10b32a18c5b9f1df/"
             "raw/c381f3e1dddd52f5226d961ee0339c6a9c3d8dde/schanuel-import-split.patch")
EXCLUDE = (
    "PadicSchanuel/Approximation/TwoBoxBounds",
    "PeriodBounds/ReturnBounds/Heights/FineCoordinates",
    "PeriodBounds/ReturnBounds/Heights/GapTransfer",
    "PeriodLemmas/Branch/Eliminate",
)
KEY = "OAI.NumberTheory.Transcendence.Schanuel"
IMP = re.compile(r"^(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([^\s]+)", re.M)
NAME = re.compile(r"OAI(?:\.[A-Za-z0-9_]+)+")
DEP_NAMES = {"mathlib", "plausible", "LeanSearchClient", "importGraph", "proofwidgets",
             "aesop", "Qq", "batteries", "Cli"}
WORDS = re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"|\b(?:admit|sorry|sorryAx|axiom|native_decide|'
                   r'unsafe|implemented_by|ofReduceBool|skipKernelTC|run_tac|run_cmd)\b')


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(b):
    return sha256(b).hexdigest()


def git_blob(b):
    return sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()


def scan(s, name):
    """Small token screen in addition to, never in place of, kernel checks."""
    offset = 0
    while match := WORDS.search(s, offset):
        word = match.group()
        offset = match.end()
        if word == "/-":
            level = 1
            while level:
                arg = re.compile(r"/-|-/").search(s, offset)
                check(arg, ("Unclosed comment", name))
                level += 1 if arg.group() == "/-" else -1
                offset = arg.end()
        elif not (word.startswith('"') or word.startswith("--")):
            raise ValueError((name, word, s.count("\n", 0, match.start())+1))


def closure(root):
    found, imports, todo = {}, set(), [KEY]
    lines = 0
    while todo:
        mod = todo.pop()
        check(NAME.fullmatch(mod), mod)
        path = mod.replace(".", "/") + ".lean"
        if path in found:
            continue
        p = root / path
        check(p.resolve().is_relative_to(root.resolve()), mod)
        raw = p.read_bytes()
        code = raw.decode("utf-8")
        scan(code, mod)
        lines += len(code.splitlines())
        found[path] = raw
        for item in IMP.findall(code):
            if item.startswith("OAI."):
                todo.append(item)
            else:
                imports.add(item)
    return found, dict(count=len(found), lines=lines, external_imports=sorted(imports),
                       sha256=sha("".join(f"{sha(b)}  {p}\n" for p, b in sorted(found.items())).encode()))


def check_extraction(before, after):
    """Check source-line provenance, independently of the patch's own checksum."""
    restores = {
        "open Matrix": "open OAI.NumberTheory.Transcendence.SL2 Matrix",
        "open Curves Matrix KaehlerDifferential":
            "open Curves MatrixApprox Arith Matrix KaehlerDifferential",
        "local instance movedInstance_Statement_26 (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩":
            "local instance (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩",
    }
    seen = set()

    def body(raw):
        return [t for t in raw.decode().splitlines() if t.strip() and not IMP.fullmatch(t)]

    for name, data in after.items():
        if name in before:
            if data != before[name]:
                check(body(data) == body(before[name]), ("Changed body", name))
            continue
        check(name.endswith("/Core.lean"), name)
        origin = name.removesuffix("/Core.lean") + ".lean"
        source = body(before[origin])
        old = iter(source)
        for line in body(data):
            if line.startswith("/-! Moved out of ") and line.endswith("which imports this file. -/"):
                continue
            if line in restores and line not in source:
                seen.add(line)
                line = restores[line]
            check(line in old, ("Not an ordered extraction", name, line))
    check(seen == set(restores), "Extraction variants differ")


def config(src, dest):
    cfg = {n: src.joinpath(n).read_bytes() for n in ("lakefile.lean", "lean-toolchain", "lake-manifest.json")}
    check(cfg["lean-toolchain"].strip() == b"leanprover/lean4:v4.34.1", "toolchain mismatch")
    lock = json.loads(cfg["lake-manifest.json"])
    deps = [e for e in lock["packages"] if e["name"] in DEP_NAMES]
    check(len(deps) == len(DEP_NAMES) and {e["name"] for e in deps} == DEP_NAMES,
          "Unexpected dependency set")
    check(any(e["name"] == "mathlib" and e["rev"] == MATHLIB for e in deps), MATHLIB)
    lock["packages"] = deps
    (dest/"lean-toolchain").write_bytes(cfg["lean-toolchain"])
    (dest/"lake-manifest.json").write_bytes((json.dumps(lock, indent=2) + "\n").encode())
    text = f'''name = "OAI"
version = "0.1.0"
fixedToolchain = true

[leanOptions]
autoImplicit = false

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "{MATHLIB}"

[[lean_lib]]
name = "OAI"

[[lean_lib]]
name = "Schanuel"

[[lean_lib]]
name = "Unconditional"
'''
    (dest/"lakefile.toml").write_bytes(text.encode())
    return cfg, {e["name"]: e["rev"] for e in deps}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source", required=True, type=Path, help="openai/math root, including its Git tree")
    ap.add_argument("--patch", required=True, type=Path)
    ap.add_argument("--dest", required=True, type=Path, help="Fresh, non-existing directory")
    ap.add_argument("--compare", type=Path, help="Compare the effective OAI closure in an existing lean/ tree")
    ap.add_argument("--independent", type=Path, help="Carlo Perassi's built-blobs.txt")
    args = ap.parse_args()
    patch = args.patch.resolve(strict=True)
    check(sha(patch.read_bytes()) == PATCH, "Unexpected patch")
    src = args.source.resolve(strict=True)
    dest = args.dest.resolve()
    check(not dest.exists(), "Destination must be new")
    tree = subprocess.check_output(["git", "-C", str(src), "ls-tree", "-r", OAI, "--", "lean"])
    ids = {p.removeprefix("lean/"): h for h, p in
           re.findall(r"^100644 blob ([a-f0-9]{40})\t(lean/[\w./-]+)$", tree.decode(), re.M)}
    before, raw_report = closure(src/"lean")
    check(len(before) == 5984, raw_report)
    skips = ["lean/OAI/NumberTheory/Transcendence/" + p + ".lean" for p in EXCLUDE]
    check(all(p[5:] not in before for p in skips), skips)
    if args.independent:
        hashes = {p:h for h,p in (line.split() for line in args.independent.read_text().splitlines())}
        check(hashes == {p:git_blob(v) for p,v in before.items()}, "Second manifest differs")
    lean = dest/"lean"
    lean.mkdir(parents=True)
    cfg, pins = config(src/"lean", lean)
    for p,v in {**before, **cfg}.items():
        check(ids[p] == git_blob(v), p)
    for p,v in before.items():
        path = lean / p
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(v)
    env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(dest.parent)}
    cmd = ["git", "-c", "core.autocrlf=false", "apply", "--no-index",
           *("--exclude="+p for p in skips), str(patch)]
    subprocess.run(cmd[:5] + ["--check"] + cmd[5:], cwd=dest, env=env, check=True)
    subprocess.run(cmd, cwd=dest, env=env, check=True)
    # The audited Windows checkout used CRLF on just the patched files.
    # Reproduce the exact bytes on all platforms instead of accepting a relaxed hash.
    changed = re.findall(r"^diff --git a/(\S+) b/", patch.read_text(encoding="utf-8"), re.M)
    changed = [p for p in changed if p not in skips]
    check(len(changed) == 32, "Unexpected changed paths")
    for p in changed:
        check(re.fullmatch(r"lean/OAI/[A-Za-z0-9_/]+\.lean", p), p)
        f = dest / p
        data = f.read_bytes().replace(b"\r\n", b"\n")
        check(b"\r" not in data, p)
        f.write_bytes(data.replace(b"\n", b"\r\n"))
    after, result = closure(lean)
    check_extraction(before, after)
    name = KEY.replace(".", "/")+".lean"
    check(after[name] == before[name], "Public statement file changed")
    if args.compare:
        live, _ = closure(args.compare.resolve(strict=True))
        check(after == live, "Closure differs from existing build inputs")
    detail = dict(openai_math=OAI, theorem=KEY, toolchain="v4.34.1", git_pins=pins,
                  original=raw_report, reduced=result, patch_sha256=PATCH, patch_url=PATCH_URL,
                  exclusions=skips, patched_crlf_files=len(changed), public_statement_sha256=sha(after[name]),
                  unchanged_reachable=sum(before.get(k) == v for k,v in after.items()),
                  generated_reachable=sorted(k for k in after if k not in before),
                  modified_reachable=sorted(k for k,v in after.items() if k in before and before[k] != v))
    report = (json.dumps(detail, indent=2, sort_keys=True)+"\n").encode()
    (dest/"inputs.json").write_bytes(report)
    if (HERE/"inputs.json").is_file():
        check((HERE/"inputs.json").read_bytes() == report, "Reconstruction differs from pinned report")
    for k in ("original", "reduced"):
        print(k, {n:v for n,v in detail[k].items() if n != "external_imports"})
    print("Verified", len(after), "reachable sources.", "Physical copies are under", lean)


if __name__ == "__main__":
    main()
