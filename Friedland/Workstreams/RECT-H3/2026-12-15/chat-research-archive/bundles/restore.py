"""Restore byte-exact research ZIP archives from GitHub text transport volumes."""
import base64, hashlib, json
from pathlib import Path
root=Path(__file__).resolve().parent
out=root/'restored'
for f in sorted(root.glob('volume-*.json')):
    for rec in json.loads(f.read_text()):
        p=Path(rec['path'])
        assert not p.is_absolute() and '..' not in p.parts
        data=base64.b64decode(rec['base64'],validate=True)
        assert len(data)==rec['size_bytes'] and hashlib.sha256(data).hexdigest()==rec['sha256']
        target=out/p
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(data)
        print(p,rec['sha256'])
