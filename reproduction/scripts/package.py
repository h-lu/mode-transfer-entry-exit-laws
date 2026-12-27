"""Produce a deterministic offline archive from a checked, explicitly listed tree."""
import argparse
import hashlib
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "SHA256SUMS"
ARCHIVE = "first-return.zip"
PREFIX = "first-return/"
PATTERNS = (
    "Makefile", "README.md", "requirements.txt",
    "paper/*.tex", "paper/first-return.pdf", "paper/figures/*.pdf", "diagrams/*.tex",
    "records/ACCEPTANCE.md", "records/LITERATURE.md", "records/RESULTS.md",
    "records/RESULTS.csv", "records/VERIFICATION.md",
    "records/evidence/*.txt", "records/evidence/*.log",
    "replication/*.py", "replication/README.md", "replication/data/*.json",
    "replication/data/*.csv", "scripts/*.py"
)


def members():
    names = []
    for pattern in PATTERNS:
        files = list(ROOT.glob(pattern))
        if not files:
            raise FileNotFoundError(pattern)
        for f in files:
            rel = f.relative_to(ROOT)
            if (not f.is_file() or f.is_symlink() or f.resolve() != f or
                    any(part.startswith(".") for part in rel.parts)):
                raise ValueError(rel)
            names.append(rel.as_posix())
    if len(names) != len(set(names)):
        raise ValueError("Overlapping archive patterns")
    return sorted(names)


def checksum(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def table():
    return "".join(f"{checksum(ROOT/name)}  {name}\n" for name in members()).encode("ascii")


def archive():
    names = sorted(members() + [MANIFEST])
    target = ROOT/ARCHIVE
    temporary = ROOT/"build"/"archive.new"
    temporary.parent.mkdir(exist_ok=True)
    with ZipFile(temporary, "w", compression=ZIP_DEFLATED) as z:
        for name in names:
            item = ZipInfo(PREFIX+name, (2026, 12, 27, 0, 0, 0))
            item.create_system = 3
            item.external_attr = 0o100644 << 16
            z.writestr(item, (ROOT/name).read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(temporary) as z:
        if z.testzip() is not None or z.namelist() != [PREFIX+n for n in names]:
            raise ValueError("Archive integrity failure")
        for name in names:
            if z.read(PREFIX+name) != (ROOT/name).read_bytes():
                raise ValueError(name)
    temporary.replace(target)
    print(f"Archive checked, {len(names)} members. SHA-256 {checksum(target)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", action="store_true",
                        help="Generate the manifest when preparing a new local snapshot.")
    args = parser.parse_args()
    output = table()
    if args.manifest:
        (ROOT/MANIFEST).write_bytes(output)
        print("Wrote", MANIFEST, "for", len(members()), "files.")
    else:
        if (ROOT/MANIFEST).read_bytes() != output:
            raise ValueError("Manifest or membership differs from the supplied package")
        archive()
