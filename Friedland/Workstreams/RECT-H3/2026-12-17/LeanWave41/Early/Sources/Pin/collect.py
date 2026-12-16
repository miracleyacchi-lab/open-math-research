"""Select only the Lean source bytes listed in this independent path
manifest. Do not compile or run any code found under the import roots."""
import argparse,hashlib,os,re,shutil
from pathlib import Path
def sha(p):
 x=hashlib.sha256()
 with p.open('rb')as fp:
  for chunk in iter(lambda:fp.read(131072),b''):x.update(chunk)
 return x.hexdigest()
def no(msg):raise SystemExit(msg)
ap=argparse.ArgumentParser()
ap.add_argument('roots',nargs='+',type=Path,help='roots of extracted source packets')
ap.add_argument('--out',type=Path,help='copy into a new directory only after full resolution')
ap.add_argument('--flat',action='store_true',help='inspect only the immediate contents of each root')
ap.add_argument('--trusted-local-symlinks',action='store_true',help='allow file links ONLY for a locally trusted build tree')
args=ap.parse_args()
here=Path(__file__).resolve().parent
def pinned(file):
 out={}
 for l in (here/file).read_text().splitlines():
  if not re.fullmatch('[0-9a-f]{64}  [A-Za-z0-9_.-]+',l):no('invalid pin file '+file)
  name=l[66:]
  if name.startswith('.') or name in out:no('bad pin '+name)
  out[name]=l[:64]
 return out
for f,h in pinned('SHA256SUMS').items():
 if sha(here/f)!=h:no('control hash mismatch '+f)
want=pinned('SOURCE_SHA256')
order=(here/'ORDER').read_text().splitlines()
if list(want)!=[k+'.lean'for k in order]:no('source index / ORDER mismatch')
ext=set((here/'EXTERNAL').read_text().splitlines())
rank={m:i for i,m in enumerate(order)}
for l in (here/'EDGES.tsv').read_text().splitlines():
 parent,child=l.split('\t')
 if child not in ext and rank[child]>=rank[parent]:no('not a topological order')
found={};ignored=set()
for folder in args.roots:
 if not folder.is_dir():no('invalid root')
 for path,dirs,files in os.walk(folder,followlinks=False):
  if args.flat:dirs.clear()
  else:dirs[:]=[d for d in dirs if not d.startswith('.')and not (Path(path)/d).is_symlink()]
  for f in files:
   if f in found or f not in want:continue
   p=Path(path)/f
   if (p.is_symlink()and not args.trusted_local_symlinks)or not p.is_file():continue
   if sha(p)==want[f]:found[f]=p
   else:ignored.add(f)
 if len(found)==len(want):break
print(f'matched={len(found)}/{len(want)} names_with_prior_mismatch={len(ignored)}')
if len(found)!=len(want):no('missing or unpinned: '+' '.join(f for f in want if f not in found))
if args.out:
 args.out.mkdir(exist_ok=False)
 for name,digest in want.items():
  target=args.out/name
  with found[name].open('rb')as src,target.open('xb')as dst:shutil.copyfileobj(src,dst)
  if sha(target)!=digest:no('copy mismatch '+name)
 print('verified flat source copies',len(want))
