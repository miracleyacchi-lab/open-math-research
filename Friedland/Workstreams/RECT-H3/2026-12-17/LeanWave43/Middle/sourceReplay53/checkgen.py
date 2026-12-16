import hashlib,sys,tarfile
from pathlib import Path as P
want={}
for l in P('GENERATED.tsv').read_text().splitlines():
 m,h,i,k=l.split('\t')
 if ('Continuation' in i)==(sys.argv[1]=='delta-final'):want[k]=h
n=len(want);num=0
with tarfile.open(fileobj=sys.stdin.buffer,mode='r|')as tar:
 for e in tar:
  if e.name not in want:continue
  assert e.isfile()
  with tar.extractfile(e) as f:
   z=hashlib.sha256()
   for s in iter(lambda:f.read(65536),b''):z.update(s);num+=len(s)
   assert z.hexdigest()==want.pop(e.name)
assert not want
print(sys.argv[1],'source hashes matched',n,'bytes',num)
