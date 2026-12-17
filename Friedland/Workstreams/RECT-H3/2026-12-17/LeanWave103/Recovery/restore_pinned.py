"""Restore exact archived source bytes, without selecting from branch HEAD."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

here = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
dest = Path(sys.argv[2]).resolve()
dest.mkdir(parents=True, exist_ok=True)
ref = '5ac508f75e69ba599dba370a71c2a1f8b0fd70d1'
info = json.loads((here / 'PROVENANCE.json').read_text())
order = (here / 'ORDER').read_text().split()
for module in order:
    datum = info[module]
    data = subprocess.check_output(['git','-C',str(repo),'show',f"{ref}:{datum['path']}"])
    assert hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()==datum['hash'], module
    (dest / (module+'.lean')).write_bytes(data)
print(f'Restored {len(order)} pinned local modules.')
