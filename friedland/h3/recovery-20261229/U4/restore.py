"""Restore the selected files or the entire snapshot. Only Python 3 is needed."""
import argparse, hashlib, json, os, tempfile, zipfile
from pathlib import Path
root=Path(__file__).resolve().parent
idx=json.loads((root/'index.json').read_text(encoding='utf8'))
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('files',nargs='*')
p.add_argument('--output',type=Path,default=root/'restored')
p.add_argument('--check',action='store_true',help='verify all selected bytes without writing outputs')
p.add_argument('--list',action='store_true')
args=p.parse_args()
if args.list:
 for f,(size,sha,_) in idx['files'].items(): print(f,size,sha)
 raise SystemExit
def require(test,msg):
 if not test:raise ValueError(msg)
seen=set()
for name in args.files or idx['files']:
 require(name in idx['files'] and name==Path(name).name and name not in ('.','..'),name)
 size,sha,segments=idx['files'][name]
 dst=args.output/name
 if not args.check:args.output.mkdir(parents=True,exist_ok=True)
 h=hashlib.sha256();total=0;tmp=None
 try:
  if not args.check and not dst.exists():tmp=tempfile.NamedTemporaryFile(dir=args.output,delete=False)
  for j,start,n in segments:
   path,length,digest,_=idx['parts'][j]
   require(path=='chunks/%04d.bin'%j,path)
   with (root/path).open('rb') as src:
    if j not in seen:
     data=src.read()
     require(len(data)==length and hashlib.sha256(data).hexdigest()==digest,path)
     seen.add(j)
    src.seek(start);b=src.read(n)
    require(len(b)==n,name)
    total+=n;h.update(b)
    if tmp:tmp.write(b)
  require(total==size and h.hexdigest()==sha,name)
  if tmp:
   tmp.close()
   if name.endswith('.zip'):
    with zipfile.ZipFile(tmp.name)as z:require(z.testzip() is None,name)
   os.link(tmp.name,dst)
  elif not args.check:
   require(dst.is_file() and hashlib.sha256(dst.read_bytes()).hexdigest()==sha,'Existing file differs: '+name)
 finally:
  if tmp:
   tmp.close();os.unlink(tmp.name)
 print('OK',name,sha,flush=True)
