"""Checks integrity of bundled bytes, not the mathematical assertions."""
from hashlib import sha256
from pathlib import Path
import csv
p=Path(__file__).resolve().parent
n=0
for row in (p/'SHA256SUMS').read_text().splitlines():
    checksum,name=row.split(maxsplit=1)
    f=p/name
    assert f.resolve().is_relative_to(p) and f.is_file(), name
    assert sha256(f.read_bytes()).hexdigest()==checksum,name
    n+=1
for row in csv.DictReader((p/'SOURCE_INDEX.tsv').open(),delimiter='\t'):
    assert (p/row['archive_path']).is_file(),row
print(f'PASS: {n} archived source versions byte-checked; all source-index archive paths exist.')
