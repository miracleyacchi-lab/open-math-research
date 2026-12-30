#!/usr/bin/env python3
"""Bounded streaming compressor for one authorized fixed-key extractor stdout; no proof checks."""
import sys,gzip,hashlib,json
from pathlib import Path
assert len(sys.argv)==2
p=Path(sys.argv[1]);assert not p.exists() and p.name=='certificate.json.gz.partial'
h=hashlib.sha256();n=0;limit=16*1024*1024
with p.open('xb') as f:
    with gzip.GzipFile(filename='',mode='wb',fileobj=f,compresslevel=6,mtime=0) as z:
        while True:
            data=sys.stdin.buffer.read(65536)
            if not data:break
            n+=len(data)
            if n>limit:raise SystemExit('r219 raw transcript size exceeds exact 16MiB resource cap')
            h.update(data);z.write(data)
assert p.stat().st_size<=limit+65536
print(json.dumps({'raw_bytes':n,'raw_sha256':h.hexdigest(),'gzip_bytes':p.stat().st_size,'gzip_sha256':hashlib.sha256(p.read_bytes()).hexdigest()}),flush=True)
