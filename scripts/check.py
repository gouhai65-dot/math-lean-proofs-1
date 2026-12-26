"""Verify the repository manifest and local cross-references without network access."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path, PurePosixPath
import re
import subprocess

from check_lean import inventory, require

BASE = Path(__file__).resolve().parents[1]
INDEX = "SHA256SUMS"


def parse_manifest(text):
    records = {}
    for line in text.splitlines():
        match = re.fullmatch(r"([a-f0-9]{64})  ([A-Za-z0-9_./-]+)", line)
        require(match is not None, "Malformed checksum line")
        sha, path = match.groups()
        item = PurePosixPath(path)
        require(not item.is_absolute() and "." not in item.parts and ".." not in item.parts and
                str(item) == path and item.parts and path != INDEX, "Unsafe manifest path")
        require(path not in records, "Duplicate entry for "+path)
        records[path] = sha
    require(bool(records), "Empty manifest")
    return records


def files():
    paths = parse_manifest((BASE/INDEX).read_text(encoding="utf-8"))
    for p, sha in paths.items():
        item = BASE/p
        require(item.resolve().is_relative_to(BASE) and item.is_file() and not item.is_symlink(), p)
        require(hashlib.sha256(item.read_bytes()).hexdigest() == sha, "Checksum mismatch for "+p)
    return paths


def check_links(p, content, entries):
    for target in re.findall(r"\]\(([^)\s]+)\)", content):
        if target.startswith("https://") or target.startswith("#"):
            continue
        part = target.split("#")[0]
        require(not re.match(r"(?:[a-zA-Z]+:|[/\\])", part), (p, target))
        local = ((BASE/p).parent/part).resolve()
        require(local.is_relative_to(BASE), (p, target))
        rel = local.relative_to(BASE).as_posix().rstrip("/")
        require(rel in entries or any(t.startswith(rel+"/") for t in entries), (p,target))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-git", action="store_true", help="Read a source archive without Git")
    args = parser.parse_args()
    entries = set(files()) | {INDEX}
    if not args.no_git and (BASE/".git").exists():
        tracked = subprocess.check_output(["git","ls-files","-z"],cwd=BASE).decode("utf-8")
        got = set(filter(None,tracked.split("\0")))
        require(got == entries, ("Manifest differs from tracked files", sorted(got^entries)))
    for path in sorted(entries):
        if path.endswith((".pdf", ".png")):
            continue
        data = (BASE/path).read_bytes()
        require(b"\r" not in data and b"\0" not in data and data.endswith(b"\n"), path)
        s = data.decode("utf-8")
        if path.endswith(".md"):
            check_links(path,s,entries)
        if path.endswith((".inc",".tex")):
            require(not re.search(r"\\(?:write18|openout|readline|immediate|directlua)\b",s),path)
            for ref in re.findall(r"\\input\{([^}]+)\}",s):
                require(ref == "layout.inc" or
                        str(PurePosixPath(path).parent/ref) in entries, (path,ref))
    names, cache = inventory()
    print(f"Verified {len(entries)-1} checksums, links, {len(names)} named declarations, "
          f"{len(cache)} Mathlib imports")


if __name__ == "__main__":
    main()
