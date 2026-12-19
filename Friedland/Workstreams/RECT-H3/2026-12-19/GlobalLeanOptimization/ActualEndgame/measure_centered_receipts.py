#!/usr/bin/env python3
"""Measure untrusted certificate transport; does not invoke Lean."""
import hashlib
import resource
import runpy
import sys
import time
import zlib

EXPECTED = "854d4d46dcd421e5ff2ecd5a37ed56b760e5ec8360c71b9ea55fbfffb822eac5"
source = sys.argv[1]
assert hashlib.sha256(open(source, "rb").read()).hexdigest() == EXPECTED
scope = runpy.run_path(source)
underlying_check = scope["check"]
main = scope["main"]
raw = bytearray()
records = 0
max_width = 0
max_packed_record = 0

def put_varint(out, value):
    assert value >= 0
    while value >= 128:
        out.append((value & 127) | 128)
        value >>= 7
    out.append(value)

class Encoder:
    def __init__(self, original):
        self.original = original
    def update(self, row):
        global records, max_width, max_packed_record
        self.original.update(row)
        aa, bb, tt, *pairs = map(bytes.strip, row.split(b","))
        a,b,t = int(aa),int(bb),int(tt)
        assert len(pairs) == a and all(0 < v < 256 for v in (a,b,t+1))
        before = len(raw)
        raw.extend((a, b, t))
        for pair in pairs:
            q, mask = map(int,pair.split(b":"))
            raw.append(q)
            put_varint(raw, mask)
        records += 1
        max_width = max(max_width, a)
        max_packed_record = max(max_packed_record, len(raw) - before)

def wrapped_check(a,b,t,H,C):
    return underlying_check(a,b,t,Encoder(H),C)

main.__globals__["check"] = wrapped_check
st = time.perf_counter()
main()
enumeration = time.perf_counter() - st
assert records == 28_335

def decode(data,T):
    p = 0
    for _ in range(records):
        a,b,t=data[p:p+3]
        p += 3
        ks=[]
        for _ in range(a):
            q = data[p]
            p += 1
            v = shift = 0
            while True:
                c = data[p]
                p += 1
                v |= (c & 127) << shift
                if c < 128:
                    break
                shift += 7
            ks.append(f"{q}:{v}")
        T.update((f"{a},{b},{t}," + ",".join(ks) + "\n").encode("ascii"))
    assert p == len(data)

t = time.perf_counter()
c = zlib.compress(raw,9)
uncompressed = zlib.decompress(c)
text_hash = hashlib.sha256()
decode(uncompressed,text_hash)
assert uncompressed == raw
print(f"pack+enumerate wall={enumeration:.3f}s; codec+text-hash wall={time.perf_counter()-t:.3f}s; own peakRSS={resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}KiB")
print(f"rows={records}; max_compartments={max_width}; binary_bytes={len(raw)}; max_row={max_packed_record}; zlib9_bytes={len(c)}")
print(f"text SHA256 roundtrip={text_hash.hexdigest()}")
print(f"binary SHA256={hashlib.sha256(raw).hexdigest()}")
