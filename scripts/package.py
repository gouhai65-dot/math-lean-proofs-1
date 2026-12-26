"""Make a deterministic source archive and collect the published PDFs."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

from check import BASE, INDEX, files, require


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--version", required=True)
    p.add_argument("--out", type=Path, default=BASE/"build"/"release")
    a = p.parse_args()
    version = a.version
    require(bool(re.fullmatch(r"v[0-9]+\.[0-9]+\.[0-9]+",version)), "Expected vX.Y.Z")
    require("version: "+version[1:]+"\n" in (BASE/"CITATION.cff").read_text(encoding="utf-8"),
            "CITATION.cff version mismatch")
    paths = sorted([*files(), INDEX])
    a.out.mkdir(parents=True,exist_ok=True)
    require(not list(a.out.iterdir()), "Choose an empty output directory")
    root = "arithmetic-and-fractals-"+version
    archive = a.out/(root+".zip")
    with ZipFile(archive,"x") as z:
        for rel in paths:
            raw = (BASE/rel).read_bytes()
            item = ZipInfo(root+"/"+rel,(2026,12,26,0,0,0))
            item.create_system = 3
            item.external_attr = 0o100644 << 16
            z.writestr(item,raw,compress_type=ZIP_DEFLATED,compresslevel=9)
            if rel.startswith("papers/") and rel.endswith(".pdf"):
                pdf_name = rel.removeprefix("papers/").replace("/", "-")
                with (a.out/pdf_name).open("xb") as f:
                    f.write(raw)
    with ZipFile(archive) as z:
        require(z.testzip() is None and z.namelist()==[root+"/"+p for p in paths], "Zip layout")
        for pth in paths:
            require(z.read(root+"/"+pth)==(BASE/pth).read_bytes(), pth)
    sums = "".join(f"{sha256(f.read_bytes()).hexdigest()}  {f.name}\n" for f in sorted(a.out.iterdir()))
    (a.out/"SHA256SUMS.txt").write_bytes(sums.encode("ascii"))
    print(sums, end="")


if __name__ == "__main__":
    main()
