"""Check an index, reachable Git objects, or release files against private local rules.

Run from the repository root. Rules never belong in the published source tree.
The output contains counts and object fingerprints, never matching strings.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import html
import io
import json
import logging
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import unicodedata
from urllib.parse import unquote
import warnings
import zipfile
from collections import Counter

MAX_FILE = 128 * 1024 * 1024
MAX_TOTAL = 1024 * 1024 * 1024
MAX_MEMBERS = 20000
MAX_DEPTH = 5


def git(*args, data=None):
    return subprocess.run(["git", *args], input=data, capture_output=True, check=True).stdout


def normalize(value):
    value = unicodedata.normalize("NFKC", value).casefold()
    return " ".join(re.sub("[\u200b-\u200f\ufeff]", "", value).split())


class Audit:
    def __init__(self, rules):
        if not isinstance(rules, dict) or set(rules) - {"deny", "patterns"}:
            raise ValueError("rules")
        deny = rules.get("deny", [])
        patterns = rules.get("patterns", [])
        if (not isinstance(deny, list) or not isinstance(patterns, list) or
                not (deny or patterns) or
                not all(isinstance(s, str) and s.strip() for s in deny + patterns)):
            raise ValueError("empty rules")
        self.deny = [normalize(s) for s in deny]
        self.patterns = [re.compile(s, re.I) for s in patterns]
        self.count = Counter()
        self.failures = set()
        self.size = 0

    def text(self, value, key):
        value = str(value)
        variants = [value]
        if "%" in value or "&" in value:
            variants.append(html.unescape(unquote(value)))
        if "\\u" in value or "\\U" in value:
            variants.append(re.sub(r"\\u([\da-fA-F]{4})", lambda m: chr(int(m[1], 16)), value))
        for part in variants:
            part = normalize(part)
            if any(s in part for s in self.deny) or any(p.search(part) for p in self.patterns):
                self.failures.add((key, "match"))
                return

    def raw(self, data, key):
        self.text(data.decode("utf-8", "replace"), key)
        if b"\0" in data or data.startswith((b"\xff\xfe", b"\xfe\xff")):
            for enc in ("utf-16le", "utf-16be"):
                self.text(data.decode(enc, "replace"), key)

    def pdf(self, data, key, depth):
        from pypdf import PdfReader
        reader = PdfReader(io.BytesIO(data), strict=False)
        if reader.is_encrypted:
            raise ValueError("encrypted")
        self.count["pdf"] += 1
        self.text(dict(reader.metadata or {}), key)
        root = reader.root_object
        if "/Metadata" in root:
            self.raw(root["/Metadata"].get_data(), key)
        for page in reader.pages:
            self.count["pages"] += 1
            self.text(page.extract_text(), key)
            for item in page.get("/Annots", []).get_object() if "/Annots" in page else []:
                obj = item.get_object()
                self.text(obj, key)
                for attr in ("/A", "/AA", "/Dest", "/Contents", "/T"):
                    if attr in obj:
                        self.text(obj[attr], key)
        for title, contents in reader.attachments.items():
            self.text(title, key)
            for payload in contents:
                self.file(title, payload, depth + 1)
        visited = set()

        def walk(value):
            from pypdf.generic import IndirectObject, StreamObject
            if isinstance(value, IndirectObject):
                token = (value.idnum, value.generation)
                if token in visited:
                    return
                visited.add(token)
                walk(value.get_object())
            elif isinstance(value, dict):
                for k, v in value.items():
                    self.text(k, key)
                    walk(v)
                if isinstance(value, StreamObject) and value.get("/Subtype") != "/Image":
                    buf = value.get_data()
                    if len(buf) > MAX_FILE:
                        raise ValueError("large stream")
                    self.text(buf.decode("utf-8", "replace"), key)
            elif isinstance(value, (tuple, list)):
                for v in value:
                    walk(v)
            elif isinstance(value, bytes):
                self.raw(value, key)
            elif isinstance(value, str):
                self.text(value, key)
        walk(reader.trailer)

    def file(self, name, data, depth=0):
        key = hashlib.sha256(data).hexdigest()[:16]
        self.size += len(data)
        self.count["files"] += 1
        if (len(data) > MAX_FILE or self.size > MAX_TOTAL or depth > MAX_DEPTH
                or self.count["files"] > MAX_MEMBERS):
            raise ValueError("budget exceeded")
        self.text(name, key)
        low = name.lower()
        try:
            if data.startswith(b"%PDF-") or low.endswith(".pdf"):
                self.text(data.decode("utf-8", "replace"), key)
                self.pdf(data, key, depth)
            elif low.endswith((".zip", ".docx", ".whl", ".jar")) or data.startswith(b"PK\x03\x04"):
                self.count["archives"] += 1
                with zipfile.ZipFile(io.BytesIO(data)) as z:
                    self.raw(z.comment, key)
                    for entry in z.infolist():
                        self.text(entry.filename, key)
                        self.raw(entry.comment, key)
                        self.raw(entry.extra, key)
                        if entry.file_size > MAX_FILE or entry.flag_bits & 1:
                            raise ValueError("unreadable member")
                        if not entry.is_dir():
                            self.file(entry.filename, z.read(entry), depth + 1)
            elif (low.endswith((".tar", ".tgz", ".tar.gz", ".tar.bz2", ".tar.xz"))
                  or data[257:262] == b"ustar"):
                self.count["archives"] += 1
                with tarfile.open(fileobj=io.BytesIO(data), mode="r:*") as t:
                    for item in t:
                        self.text((item.name, item.uname, item.gname, item.linkname, item.pax_headers), key)
                        if item.size > MAX_FILE:
                            raise ValueError("large member")
                        if item.isfile():
                            self.file(item.name, t.extractfile(item).read(), depth + 1)
            elif data.startswith(b"\x1f\x8b") or low.endswith(".gz"):
                with gzip.GzipFile(fileobj=io.BytesIO(data)) as g:
                    self.file(name.removesuffix(".gz"), g.read(MAX_FILE + 1), depth + 1)
            elif low.endswith((".7z", ".rar", ".zst", ".xz", ".bz2", ".jsonl")):
                raise ValueError("unsupported or excluded")
            else:
                self.raw(data, key)
        except Exception:
            self.failures.add((key, "unreadable or excluded"))

    def objects(self, names):
        with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.DEVNULL) as proc:
            try:
                for oid, name in names.items():
                    proc.stdin.write(oid + b"\n")
                    proc.stdin.flush()
                    full, kind, length = proc.stdout.readline().split()
                    if full != oid or not 0 <= int(length) <= MAX_FILE:
                        raise ValueError("invalid object")
                    data = proc.stdout.read(int(length))
                    if len(data) != int(length) or proc.stdout.read(1) != b"\n":
                        raise ValueError("short object")
                    if kind == b"blob":
                        self.file(name, data)
                    elif kind in (b"commit", b"tag", b"tree"):
                        self.count[kind.decode()] += 1
                        self.raw(data, oid.decode()[:12])
                    else:
                        raise ValueError("unknown kind")
            finally:
                proc.stdin.close()
            if proc.wait():
                raise ValueError("git read error")

    def staged(self):
        objects = {}
        for row in git("ls-files", "--stage", "-z").split(b"\0"):
            if row:
                head, path = row.split(b"\t", 1)
                mode, oid, stage = head.split()
                if stage != b"0" or mode not in (b"100644", b"100755"):
                    raise ValueError("non-file index entry")
                name = path.decode()
                self.text(name, oid.decode()[:12])
                objects[oid] = name
        self.objects(objects)
        self.raw(git("var", "GIT_AUTHOR_IDENT"), "author")
        self.raw(git("var", "GIT_COMMITTER_IDENT"), "committer")

    def history(self, refs):
        if git("rev-parse", "--is-shallow-repository").strip() != b"false":
            raise ValueError("incomplete history")
        for ref in refs:
            if ref.startswith("-") and ref != "--all":
                raise ValueError("invalid revision")
            self.text(ref, "ref")
        if "--all" in refs:
            self.raw(git("for-each-ref", "--format=%(refname)"), "ref")
        rows = git("rev-list", "--objects", *refs, "--").splitlines()
        if not rows:
            raise ValueError("no objects")
        self.objects({r.partition(b" ")[0]: r.partition(b" ")[2].decode() for r in rows})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, help="private JSON rules outside the tracked files")
    parser.add_argument("--staged", action="store_true", help="scan the entire Git index and identities")
    parser.add_argument("--history", metavar="REV", action="append", help="scan a Git revision or range")
    parser.add_argument("--all-refs", action="store_true", help="scan every reachable object in a full clone")
    parser.add_argument("files", nargs="*", type=Path, help="additional files or directories")
    args = parser.parse_args()
    path = args.config or Path(git("rev-parse", "--git-common-dir").decode().strip()) / "privacy.json"
    audit = Audit(json.loads(path.read_text(encoding="utf-8-sig")))
    if args.staged or not (args.history or args.all_refs or args.files):
        audit.staged()
    if args.history or args.all_refs:
        audit.history(["--all"] if args.all_refs else args.history)
    for top in args.files:
        if top.is_symlink() or not top.exists():
            raise ValueError("invalid path")
        for f in (top.rglob("*") if top.is_dir() else [top]):
            if f.is_symlink() or ".git" in f.parts or f.resolve() == path.resolve():
                raise ValueError("private or linked input")
            if f.is_file():
                if f.stat().st_size > MAX_FILE:
                    raise ValueError("large file")
                audit.file(f.relative_to(top.parent).as_posix(), f.read_bytes())
    print("Checked", dict(audit.count))
    for key, reason in sorted(audit.failures):
        print("Blocked", key, reason)
    return int(bool(audit.failures))


if __name__ == "__main__":
    logging.disable(logging.CRITICAL)
    warnings.filterwarnings("ignore")
    try:
        sys.exit(main())
    except Exception as error:
        print("Privacy check incomplete. Check configuration, dependencies and inputs.",
              type(error).__name__, file=sys.stderr)
        sys.exit(2)
