from pathlib import Path
import hashlib,gzip
root=Path(__file__).resolve().parent
for line in (root/'SOURCE_SHA256').read_text().splitlines():
    target,fn=line.split()
    p=root/fn
    if not p.exists():
        data=gzip.decompress(b''.join(q.read_bytes() for q in sorted(root.glob(fn+'.gz.*'))))
        assert hashlib.sha256(data).hexdigest()==target
        p.write_bytes(data)
    assert hashlib.sha256(p.read_bytes()).hexdigest()==target
    print('OK',fn)
