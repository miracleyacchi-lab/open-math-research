from pathlib import Path
from hashlib import sha256
import re, sys
base, src = map(Path, sys.argv[1:])
entries = {n:(src/'Third'/n).read_bytes() for n in (
    'third.py','third.txt','third.log','quick.cpp','THIRD.md','BRIDGE.md','REPLAY.log','INDEPENDENT.log','independent.py','SHA256SUMS')}
for n in ('BAND-LIFT.ja.md','LIVE-MANIFEST.log','live_manifest.py'):
    entries[n]=(src/'Main'/n).read_bytes()
for n in ('third.tsv','BAND-980.in','BAND-980.log','select980.py','SELECTION.log'):
    entries[n]=(base/n).read_bytes()
if (base/'BAND-980.replayed').is_file() and (base/'BAND-980.replayed').read_bytes()==entries['BAND-980.log']:
    entries['BAND-980.replay.log']=(base/'BAND-980.replay.log').read_bytes()
    assert b'PASS 980' in entries['BAND-980.replay.log']
packet = [(base/'README.ja.md').read_bytes(),b'\nEach BEGIN gives exact byte count and SHA-256.\n']
for n, raw in entries.items():
    raw.decode('utf8','strict')
    packet.extend((f'\n=== BEGIN {n} bytes={len(raw)} sha256={sha256(raw).hexdigest()} ===\n'.encode(),
                   raw, f'\n=== END {n} ===\n'.encode()))
data=b''.join(packet)
seen={}
for m in re.finditer(rb'^=== BEGIN (.+) bytes=(\d+) sha256=([a-f0-9]{64}) ===\n',data,re.M):
    raw=data[m.end():m.end()+int(m[2])]
    assert sha256(raw).hexdigest()==m[3].decode()
    seen[m[1].decode()] = raw
assert seen==entries
f=base/'Gemini-LOWDEFICIT-THIRD-BAND980.txt'
f.write_bytes(data)
print(len(seen),len(data),sha256(data).hexdigest())
