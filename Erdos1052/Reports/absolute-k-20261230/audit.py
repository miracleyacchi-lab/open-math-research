"""Byte-level inventory of the old and new research. Does not execute historical files."""
from pathlib import Path
import hashlib, csv, zipfile, os
os.chdir(Path(__file__).resolve().parent)
if not __debug__:
    raise SystemExit("Run without -O")
def digest(b):
    return hashlib.sha256(b).hexdigest()

original = Path('original/Erdos1052_20261230_verification.zip')
assert digest(original.read_bytes()) == 'cbfa65cf141eb29d4b6195465b13d855f2fe10d5fe4006a66152eefd8f08b0e5'
with zipfile.ZipFile(original) as z:
    raw = [m for m in z.infolist() if not m.is_dir()]
    assert len(raw)==16
    for m in raw:
        assert z.read(m)==(Path("archive")/Path(m.filename).name).read_bytes()
print("Verified original ZIP and its 16 members.")
n=0
for line in Path('archive/inputs.txt').read_text(encoding="utf-8").splitlines()[2:]:
    h,f=line.split('  ',1)
    assert digest((Path("history")/f).read_bytes())==h
    n+=1
assert n==38
print("Verified 38 archives against inputs.txt.")
seen=set()
with open("sources/INDEX.tsv",encoding="utf-8") as fh:
    for row in csv.DictReader(fh,delimiter="\t"):
        with zipfile.ZipFile(Path("sources")/row["archive"]) as z:
            b=z.read(row["name"])
            assert len(b)==int(row["bytes"]) and digest(b)==row["sha256"]
            assert row["name"] not in seen
            seen.add(row["name"])
assert len(seen)==299
print("Verified 299 additional source files against INDEX.tsv.")
if Path('new/SHA256SUMS').exists():
    for line in Path('new/SHA256SUMS').read_text().splitlines():
        h,f=line.split('  ',1)
        assert digest((Path("new")/f).read_bytes())==h
    print("Verified new/SHA256SUMS.")
import tarfile, io
members = {line.split('  ',1)[1]:line.split('  ',1)[0] for line in Path('recovery/SHA256SUMS').read_text().splitlines()}
assert len(members)==20
with tarfile.open(fileobj=io.BytesIO(b''.join(p.read_bytes() for p in sorted(Path('recovery').glob('E1052-backups.tar.xz.*')))),mode='r|xz') as tf:
    for m in tf:
        assert m.isfile() and digest(tf.extractfile(m).read())==members.pop(m.name)
assert not members
print("Verified all 20 original synchronization and recovery ZIPs.")
