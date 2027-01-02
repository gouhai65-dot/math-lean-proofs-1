"""Check the PDF pairs, their navigation, embedded fonts and bibliography links."""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from urllib.parse import urlparse

from pypdf import PdfReader
from pypdf.generic import DictionaryObject, IndirectObject, ArrayObject

ROOT = Path(__file__).resolve().parents[1]
FORBIDDEN = frozenset(("/AA", "/JavaScript", "/JS", "/Launch", "/RichMedia", "/EmbeddedFiles",
                       "/AF", "/Collection", "/EF", "/AcroForm", "/XFA", "/Filespec",
                       "/OpenEmbedded", "/SubmitForm", "/GoToR", "/NextPageAction", "/Metadata"))
META = {"/Author", "/Title", "/Creator", "/Producer", "/Subject", "/CreationDate",
        "/ModDate", "/Trapped", "/PTEX.Fullbanner", "/Keywords"}
CHECK = re.compile(r"(?:[a-z]:[\\/](?:users|home|documents|windows|tmp|var)[\\/]|"
                   r"/(?:users|home|tmp|private|var)/|file://|localhost|"
                   r"[\w.\-+]+@[\w.\-]+\.[a-z]{2,}|(?:gh[pousr]_|github_pat_)[\w-]{12,}|"
                   r"-----BEGIN [A-Z ]*PRIVATE KEY)", re.I)


def require(condition, context):
    if not condition:
        raise ValueError(str(context))


def objects(r):
    seen = set()
    todo = [r.trailer]
    for gen, table in r.xref.items():
        if gen != 65535:
            todo.extend(IndirectObject(i, gen, r) for i in table if i > 0)
    todo.extend(IndirectObject(i, 0, r) for i in r.xref_objStm)
    while todo:
        o = todo.pop()
        if isinstance(o, IndirectObject):
            ident = o.idnum, o.generation
            if ident in seen:
                continue
            seen.add(ident)
            o = o.get_object()
        if isinstance(o, DictionaryObject):
            yield o
            todo.extend(o.values())
        elif isinstance(o, ArrayObject):
            todo.extend(o)


def review(path, links, keys, author="Arithmetic and Fractals"):
    raw = path.read_bytes()
    require(raw.strip().endswith(b"%%EOF") and raw.count(b"startxref") == 1, path)
    r = PdfReader(path, strict=True)
    require(not r.is_encrypted and len(r.pages) > 0 and not r.attachments, path)
    md = dict(r.metadata or {})
    require(md.get("/Author") == author and md.get("/Title"), (path, md.keys()))
    require(not (set(md)-META) and not CHECK.search(str(md)), path)
    root = r.trailer["/Root"]
    require(isinstance(root.get("/OpenAction", []), (list, ArrayObject)), "action on open")
    targets = set(r.named_destinations)
    require({k[5:] for k in targets if k.startswith("cite.")} == keys, "citation anchors")
    for key, dest in r.named_destinations.items():
        require(r.get_destination_page_number(dest) in range(len(r.pages)), key)
    fonts = set()
    uris = set()
    actions = Counter()
    for o in objects(r):
        require(not (set(o) & FORBIDDEN), (path, set(o) & FORBIDDEN))
        require(o.get("/Type") not in {"/Filespec", "/EmbeddedFile"}, path)
        if o.get("/Type") == "/Annot":
            require(o.get("/Subtype") == "/Link" and "/A" in o, "unexpected annotation")
        if "/URI" in o:
            require(o.get("/S") == "/URI", "unexpected URI")
        if "/S" in o and o.get("/Type") not in ("/Page", "/Pages", "/XRef", "/ObjStm"):
            s = str(o["/S"])
            require(s in ("/GoTo", "/URI", "/Transparency", "/D"), (path, s))
            actions[s] += 1
            if s == "/URI":
                uri = str(o["/URI"])
                parts = urlparse(uri)
                require(parts.scheme == "https" and uri in links, (path,"unexpected external link"))
                uris.add(uri)
            if s == "/GoTo":
                dest = o["/D"]
                require(isinstance(dest, ArrayObject) or dest in targets, (path, dest))
        if o.get("/Type") == "/Font" and o.get("/Subtype") != "/Type0":
            descriptor = o.get("/FontDescriptor")
            require(descriptor is not None, (path, o.get("/BaseFont")))
            descriptor = descriptor.get_object()
            embedded = [descriptor[s] for s in ("/FontFile", "/FontFile2", "/FontFile3") if s in descriptor]
            require(len(embedded) == 1 and len(embedded[0].get_data()) > 0, path)
            fonts.add(str(o.get("/BaseFont")).lstrip("/").split("+")[-1])
        for v in o.values():
            if isinstance(v, str):
                require(not CHECK.search(v), (path,"unexpected string"))
    require(uris == links and fonts, (path, links-uris))
    for j, page in enumerate(r.pages):
        require(abs(float(page.mediabox.width)-595.28)<1 and
                abs(float(page.mediabox.height)-841.89)<1, path)
        text = page.extract_text()
        require(len(text.strip())>45 and not CHECK.search(text) and "??" not in text, (path,j+1))
    anchors = sorted(t for t in targets if not t.startswith("page."))
    return {"lang":path.stem, "pages":len(r.pages), "title":md["/Title"],
            "sha256":sha256(raw).hexdigest(), "fonts":sorted(fonts), "links":sorted(uris),
            "actions":dict(actions), "anchors":anchors}


def pair(src, dest):
    contents = (src/"references.bib").read_text(encoding="utf-8")
    keys = set(re.findall(r"^@\w+\{([^,]+),", contents, re.M))
    links = set()
    for name, prefix in [("eprint","https://arxiv.org/abs/"), ("doi","https://doi.org/"),
                         ("url","")]:
        links.update(prefix+x for x in re.findall(
            r"^\s*"+name+r"\s*=\s*\{([^{}]+)\}", contents, re.M | re.I))
    article = (src/"article.inc").read_text(encoding="utf-8")
    cited = {s.strip() for t in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", article)
             for s in t.split(",")}
    labels = re.findall(r"\\label\{([^}]+)\}", article)
    require(cited == keys == set(re.findall(r"\\bibitem\{([^}]+)\}", article)),
            (src, "bibliography mismatch", cited^keys))
    require(len(labels) == len(set(labels)), (src, "duplicate labels"))
    require(set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", article)) <= set(labels), "unknown refs")
    reports = [review(dest/(lang+".pdf"), links, keys) for lang in ("en","zh")]
    require(reports[0]["anchors"] == reports[1]["anchors"], (src, "bilingual numbering"))
    print(src.name, "pages", [r["pages"] for r in reports], "anchors", len(reports[0]["anchors"]),
          "sources", len(keys), "external links", len(links))
    return reports


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("names", nargs="*")
    p.add_argument("--pdf-dir", type=Path, default=ROOT/"papers")
    p.add_argument("--output", type=Path)
    a = p.parse_args()
    folders = sorted(f.parent for f in (ROOT/"papers").glob("*/article.inc"))
    require(folders and not set(a.names)-{d.name for d in folders}, "check paper names")
    results = {src.name:pair(src, a.pdf_dir/src.name)
               for src in folders if not a.names or src.name in a.names}
    if a.output:
        a.output.parent.mkdir(parents=True, exist_ok=True)
        a.output.write_text(json.dumps(results, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
