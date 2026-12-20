#!/usr/bin/env python3
"""Clip the original THIRD manifest to master-row-3 BAND requests (not THIRD_GAP)."""
from pathlib import Path
from hashlib import sha256
from sys import argv
manifest, log, output = map(Path, argv[1:])
def digest(x): return sha256(x).hexdigest()
data = manifest.read_bytes()
assert digest(data) == '7462636b627642e25ea980349382034ea4e4f50bf059f6e67d27816ba9ff11d6'
raw = log.read_bytes()
assert digest(raw) == '34522338f4165d191d3b3af3c0a5db50fcdf9f486c8dd7a647c29c6ba0c28d12'
loglines = {}
for line in raw.splitlines(keepends=True):
    a,b,c,E,seed,lag,peak,total = map(int,line.split())
    assert (a,b,c) not in loglines
    L = a+b-2
    assert E == a*b*L//(L+c)
    assert 1 <= seed <= 12 and total == c*(E-L) and 0 <= lag <= 6*(E-L)
    loglines[a,b,c] = line
requests = []
sat = 0
all_requests = []
for line in data.splitlines():
    cols = line.split()
    a,b,E,cmin,cmax,x = map(int,cols[:6])
    if cols[6] != b'rank': continue
    key = (a,b,x)
    all_requests.append(key)
    if a < 13 or x < max(cmin,a+b+3): continue
    requests.append(key)
    sat += x-max(cmin,a+b+3)+1
assert len(all_requests) == 2282 and len(loglines) == 2282 and set(all_requests) == set(loglines)
assert len(requests) == len(set(requests)) == 980 and sat == 3278
request_data = ''.join(f'{a} {b} {c}\n' for a,b,c in requests).encode()
assert digest(request_data) == '39124d88bc71aa5e6093a5f2f211a8b7333ee9ae3e02cf29609919a955ef9578'
output.mkdir(parents=True, exist_ok=True)
(output/'BAND-980.in').write_bytes(request_data)
records = b''.join(loglines[k] for k in requests)
(output/'BAND-980.log').write_bytes(records)
print(f'980 unique BAND endpoints; {sat} input triples in the 980 live prefixes')
print('BAND-980.in ', digest(request_data))
print('BAND-980.log', digest(records))
