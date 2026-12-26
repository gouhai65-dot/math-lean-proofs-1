"""Check the locked Lean project, audit every named proof and verify the dependency pins."""
from __future__ import annotations

import argparse
from pathlib import Path
import json
import re
import subprocess

BASE = Path(__file__).resolve().parents[1]
LEAN = BASE/"lean"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
TOOLCHAIN = "leanprover/lean4:v4.37.1"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def command(args, folder=LEAN, capture=False):
    print("+", " ".join(args), flush=True)
    if not capture:
        subprocess.run(args, check=True, cwd=folder)
        return ""
    proc = subprocess.run(args, cwd=folder, text=True, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        print(proc.stdout)
        proc.check_returncode()
    return proc.stdout


def inventory():
    require((LEAN/"lean-toolchain").read_text().strip() == TOOLCHAIN, "Toolchain")
    project = (LEAN/"lakefile.toml").read_text(encoding="utf-8")
    require(MATHLIB in project and "mathlib4.git" in project, "Mathlib configuration")
    srcs = sorted((LEAN/"ExactResults").glob("*.lean"))
    modules = {"ExactResults."+f.stem for f in srcs}
    lib = (LEAN/"ExactResults.lean").read_text(encoding="utf-8")
    require(set(re.findall(r"^public import (\S+)", lib, re.M)) == modules, "Module set")
    names = set()
    cache = set()
    forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b")
    for path in [*srcs, LEAN/"ExactResults.lean", LEAN/"Audit.lean"]:
        content = path.read_text(encoding="utf-8")
        require(not forbidden.search(content), path.name+" contains an excluded construct")
        if path not in srcs:
            continue
        ns = "ExactResults."+path.stem
        require("\nnamespace "+ns+"\n" in content and "\nend "+ns+"\n" in content,
                "Namespace "+ns)
        ns_names = re.findall(r"^(?:theorem|lemma|instance) ([^\s:]+)", content, re.M)
        require(len(ns_names) == len(set(ns_names)) and len(ns_names)>0, "Names in "+ns)
        names.update(ns+"."+key for key in ns_names)
        imports = set(re.findall(r"^(?:public )?import (\S+)", content, re.M))
        require(all(m.startswith("Mathlib.") or m in modules for m in imports), "Imports")
        cache.update(m for m in imports if m.startswith("Mathlib."))
    ledger = (LEAN/"Audit.lean").read_text(encoding="utf-8")
    audited = re.findall(r"^#print axioms (\S+)$", ledger, re.M)
    require(len(audited) == len(names) and set(audited) == names, "Audit coverage")
    return names, sorted(cache)


def dependencies(lock):
    pkgs = json.loads(lock)["packages"]
    require(any(p["name"]=="mathlib" and p["rev"]==MATHLIB for p in pkgs), "Mathlib lock")
    for p in pkgs:
        require(p["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", p["rev"]), "Commit pin")
        target = LEAN/".lake"/"packages"/p["name"]
        value = command(["git", "rev-parse", "HEAD"], folder=target, capture=True).strip()
        require(value == p["rev"], p["name"]+" changed its commit")
        changes = command(["git","status","--porcelain","--untracked-files=no"],
                          folder=target,capture=True)
        require(not changes.strip(), p["name"]+" has tracked changes")
        print(p["name"], value)


def audit_report(result, names):
    entries = {}
    report = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
    for m in report.finditer(result):
        key, used = m.groups()
        deps = {x.strip() for x in used.split(",")} if used else set()
        require(key in names and key not in entries and deps <= STANDARD, (key,sorted(deps)))
        entries[key] = sorted(deps)
    require(set(entries) == names, ("Missing proof reports", sorted(names-set(entries))))
    require(not report.sub("",result).strip(), "Unexpected diagnostics in axiom report")
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true",
                        help="Fetch compiled modules from the Mathlib cache before building")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    names, cache = inventory()
    manifest = LEAN/"lake-manifest.json"
    lock = manifest.read_bytes()
    require("version 4.37.1" in command(["lean","--version"], capture=True), "Lean version")
    if args.cache:
        command(["lake","exe","cache","get",*cache])
    command(["lake","build"])
    require(lock == manifest.read_bytes(), "Unexpected lockfile rewrite")
    dependencies(lock)
    result = command(["lake","env","lean","Audit.lean"],capture=True)
    print(result, end="")
    entries = audit_report(result,names)
    if args.output:
        args.output.parent.mkdir(parents=True,exist_ok=True)
        args.output.write_text(json.dumps(entries,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print(f"Verified {len(entries)} named declarations")


if __name__ == "__main__":
    main()
