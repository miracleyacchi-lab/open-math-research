from pathlib import Path as P
import hashlib,json
d=P(__file__).resolve().parent
for v in json.loads((d/'INDEX.json').read_text()).values():
 data=b''
 for name,size,pin in v['parts']:
  raw=(d/name).read_bytes();assert len(raw)==size and hashlib.sha256(raw).hexdigest()==pin;data+=raw
 assert len(data)==v['size'] and hashlib.sha256(data).hexdigest()==v['sha256']
 (d/v['filename']).write_bytes(data);print(v['filename'],v['sha256'])
