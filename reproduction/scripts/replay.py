"""Rebuild in a new folder using only text sources and the reference manifest."""
from pathlib import Path
import shutil
import subprocess
from tempfile import mkdtemp

from package import ROOT, ARCHIVE, MANIFEST, checksum, members, table


def generated(f):
    return f.startswith("replication/data/") or f.endswith(".pdf")


def replay():
    if (ROOT/MANIFEST).read_bytes() != table():
        raise ValueError("Check the supplied package before the replay")
    target = Path(mkdtemp(prefix="replay-", dir=ROOT/"build"))
    names = members()
    derived = [name for name in names if generated(name)]
    print("Rebuilding without", len(derived), "generated files in", target.name, flush=True)
    for name in names+[MANIFEST]:
        if not generated(name):
            f = target/name
            f.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(ROOT/name, f)
    subprocess.run(["make", "reproduce"], cwd=target, check=True)
    differences = [name for name in names if checksum(ROOT/name) != checksum(target/name)]
    if differences:
        raise ValueError("Replay passed the substantive checks but bytes differ for " +
                         ", ".join(differences))
    subprocess.run(["make", "bundle"], cwd=target, check=True)
    if (ROOT/ARCHIVE).exists() and checksum(ROOT/ARCHIVE) != checksum(target/ARCHIVE):
        raise ValueError("Archive byte mismatch")
    print(f"Replay matched all {len(names)} files. Regenerated SHA-256 {checksum(target/ARCHIVE)}")


if __name__ == "__main__":
    replay()
