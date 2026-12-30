from pathlib import Path
from zipfile import ZipFile
from hashlib import sha256
import json,io
p=Path(__file__).resolve().parent
man=json.loads((p/'slice-manifest.json').read_text())
raw=b''
for a in man['parts']:
 with ZipFile(p/a['name']) as z:
  assert json.loads(z.read('slice-manifest.json'))==man
  s=z.read(a['member']);assert len(s)==a['bytes'] and sha256(s).hexdigest()==a['sha256']
  raw+=s
assert len(raw)==man['size'] and sha256(raw).hexdigest()==man['sha256']
assert ZipFile(io.BytesIO(raw)).testzip() is None
(p/man['name']).open('xb').write(raw)
print('exact archive restored')
