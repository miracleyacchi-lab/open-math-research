#!/usr/bin/env python3
"""Resolve the pinned source files only; no code is run from the input tree."""
from pathlib import Path
import argparse, hashlib, io, re, tarfile, tempfile
from collections import defaultdict
p=argparse.ArgumentParser()
p.add_argument("base",type=Path,help="complete checkout at revision in SELECTION.json")
p.add_argument("out",type=Path,help="new flat source directory")
args=p.parse_args()
here=Path(__file__).resolve().parent
def require(b,msg):
 if not b:raise SystemExit(msg)
def oid(b):return hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()
def sha(b):return hashlib.sha256(b).hexdigest()
def lines(file):return (here/file).read_text().splitlines()
def tsv(name):return [line.split('\t')for line in lines(name+'.tsv')]
def safe(root,rel):
 base=root.resolve();target=(base/rel).resolve()
 require(base in target.parents,'unsafe path '+rel)
 return target
for row in lines('SHA256SUMS'):
 h,name=row.split('  ',1)
 require(sha(safe(here,name).read_bytes())==h,'control hash mismatch: '+name)
want={f[:-5]:h for h,f in (line.split('  ',1)for line in lines('SOURCE_SHA256'))}
order=lines('ORDER')
require(list(want)==order and len(set(order))==len(order),'bad source order')
rank={m:i for i,m in enumerate(order)}
ext=set(lines('EXTERNAL'))
for u,v in tsv('EDGES'):require(v in ext or rank[v]<rank[u],'non-topological order')
done=set()
args.out.mkdir(exist_ok=False)
def write(m,b):
 require(m in want and m not in done and re.fullmatch(r'[A-Za-z0-9_]+',m),'duplicate or invalid module: '+m)
 require(sha(b)==want[m],'source hash mismatch: '+m)
 with (args.out/(m+'.lean')).open('xb')as fp:fp.write(b)
 done.add(m)
for src in sorted((here/'src').glob('*.lean')):write(src.stem,src.read_bytes())
for m,key,name in tsv('BASE'):
 b=safe(args.base,name).read_bytes()
 require(oid(b)==key,'base blob mismatch: '+name)
 write(m,b)
members=defaultdict(dict);parts=defaultdict(list)
for m,a,name in tsv('MEMBERS'):members[a][name]=m
for a,key,path in tsv('PARTS'):parts[a].append((key,path))
for a,w in members.items():
 with tempfile.TemporaryFile()as stream:
  for key,path in parts[a]:
   b=safe(args.base,path).read_bytes()
   require(oid(b)==key,'archive part mismatch: '+path)
   stream.write(b)
  stream.seek(0)
  with tarfile.open(fileobj=stream,mode='r|*')as tar:
   for ent in tar:
    if ent.name not in w:continue
    require(ent.isfile() and ent.size<64*1024*1024,'invalid member: '+ent.name)
    write(w.pop(ent.name),tar.extractfile(ent).read())
    if not w:break
  require(not w,'missing archive members: '+str(list(w)))
require(done==set(want),'missing modules: '+str(sorted(set(want)-done)))
print('matched and recovered',len(done),'sources; no Lean build run')
