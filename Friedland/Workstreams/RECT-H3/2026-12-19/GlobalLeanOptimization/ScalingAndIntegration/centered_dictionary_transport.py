#!/usr/bin/env python3
"""Compare per-axis mask dictionary transport with raw mask transport.
This is an untrusted codec, not a Lean certificate format."""
import hashlib, itertools, runpy, resource, sys, time, zlib

EXPECTED="854d4d46dcd421e5ff2ecd5a37ed56b760e5ec8360c71b9ea55fbfffb822eac5"
assert hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest()==EXPECTED
legacy=runpy.run_path(sys.argv[1])
check=legacy["check"]
scope=legacy["main"].__globals__
orig_digest=hashlib.sha256()
rowgroups={}
def varint(buf,n):
    assert n>=0
    while n>=128:
        buf.append((n&127)|128)
        n>>=7
    buf.append(n)
class Capture:
    def __init__(self,H):self.H=H
    def update(self,row):
        self.H.update(row);orig_digest.update(row)
        aa,bb,tt,*packets=row.rstrip().split(b",")
        a,b,t=int(aa),int(bb),int(tt)
        rowgroups.setdefault(a,[]).append((b,t,tuple(tuple(map(int,p.split(b":"))) for p in packets)))
scope["check"]=lambda a,b,t,H,C:check(a,b,t,Capture(H),C)
timer=time.perf_counter()
legacy["main"]()
print("archive enumeration seconds",round(time.perf_counter()-timer,3))
dt=bytearray()
raw=bytearray()
packet_ids=0
for a,rows in sorted(rowgroups.items()):
    keys={}
    records=[]
    for b,t,packets in rows:
        M,K,d,e,X=legacy["graph"](a,b,t)
        assert len(packets)==a
        ids=[]
        raw.extend((a,b,t))
        for m,dd,(q,bits) in zip(M,d,packets):
            key=(m,dd,q,bits)
            ids.append(keys.setdefault(key,len(keys)))
            raw.append(q);varint(raw,bits)
        records.append((b,t,ids))
    packet_ids+=len(keys)
    dt.append(a)
    varint(dt,len(keys))
    for m,dd,q,mask in keys:
        dt.extend((m,dd,q))
        varint(dt,mask)
    varint(dt,len(records))
    for b,t,ids in records:
        dt.extend((b,t))
        for i in ids:varint(dt,i)

def parse(dt):
    p=0
    def byte():
        nonlocal p
        v=dt[p];p+=1;return v
    def get():
        n=0;s=0
        while True:
            v=byte();n|=(v&127)<<s
            if v<128:return n
            s+=7
    while p<len(dt):
        a=byte()
        items=[(byte(),byte(),byte(),get()) for _ in range(get())]
        for _ in range(get()):
            b,t=byte(),byte()
            M,_,d,_,_=legacy["graph"](a,b,t)
            pairs=[items[get()] for _ in range(a)]
            assert all(m==M[i] and dd==d[i] for i,(m,dd,_,_) in enumerate(pairs))
            yield (f"{a},{b},{t},"+",".join(f"{q}:{v}" for _,_,q,v in pairs)+"\n").encode("ascii")
dtc=zlib.compress(dt,9)
dct=hashlib.sha256()
parsed=0
for row in parse(zlib.decompress(dtc)):
    dct.update(row);parsed+=1
assert parsed==28335 and dct.digest()==orig_digest.digest()
print("rows",parsed,"dictionary_entries",packet_ids,"paired_sha256",dct.hexdigest())
print("raw mask bytes",len(raw),"zlib",len(zlib.compress(raw,9)))
print("dictionary bytes",len(dt),"zlib",len(dtc))
print("wall",round(time.perf_counter()-timer,3),"maxRSS_KiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

globalkeys={}
globalrows=[]
for a,rows in sorted(rowgroups.items()):
    for b,t,packets in rows:
        M,_,d,_,_=legacy["graph"](a,b,t)
        assert len(packets)==a
        ids=[]
        for m,dd,(q,bits) in zip(M,d,packets):
            key=(m,dd,q,bits)
            ids.append(globalkeys.setdefault(key,len(globalkeys)))
        globalrows.append((a,b,t,ids))
gb=bytearray()
varint(gb,len(globalkeys))
for m,d,q,mask in globalkeys:
    gb.extend((m,d,q))
    varint(gb,mask)
varint(gb,len(globalrows))
for a,b,t,ids in globalrows:
    gb.extend((a,b,t))
    for i in ids:varint(gb,i)
def parse_global(data):
    p=0
    def b():
        nonlocal p
        v=data[p];p+=1;return v
    def n():
        v=sh=0
        while True:
            x=b();v|=(x&127)<<sh
            if x<128:return v
            sh+=7
    keys=[(b(),b(),b(),n()) for _ in range(n())]
    for _ in range(n()):
        a,b0,t=b(),b(),b()
        M,_,dd,_,_=legacy["graph"](a,b0,t)
        pairs=[keys[n()] for _ in range(a)]
        assert all(m==M[i] and d==dd[i] for i,(m,d,_,_) in enumerate(pairs))
        yield (f"{a},{b0},{t},"+",".join(f"{q}:{v}" for _,_,q,v in pairs)+"\n").encode("ascii")
    assert p==len(data)
gc=zlib.compress(gb,9)
gh=hashlib.sha256()
for line in parse_global(zlib.decompress(gc)):gh.update(line)
assert gh.digest()==dct.digest()
print("global entries",len(globalkeys),"bytes",len(gb),"zlib",len(gc),"paired_sha256",gh.hexdigest())
print("combined transport wall",round(time.perf_counter()-timer,3),"maxRSS_KiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
