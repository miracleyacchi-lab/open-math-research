"""Download sparse original source+receipt matches (no Lean and no unpinned URL)."""
import pathlib,urllib.request,hashlib,json,concurrent.futures,sys
r=pathlib.Path.cwd()
index={b:a.split()[2] for a,b in (line.split('\t',1) for line in (r/'h3-p38-recovery-0412/research-tree.tsv').read_text().splitlines() if '\t' in line)}
ref='847c9790cfc6022be0ddf6176d8a86cbde808412'
base=f'https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/{ref}/'
out=r/'h3-root-1328/custody';out.mkdir(exist_ok=True)
mods=sys.argv[1:]
def fetch(p):
 with urllib.request.urlopen(base+p,timeout=10) as b:return b.read()
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def read(m):
 paths=[p for p in index if p.endswith(f'/Verified/{m}/{m}.lean') and '/PaperV4EvidenceAudit/' in p and p.rsplit('/',1)[0]+'/receipt.json' in index]
 for p in paths:
  try:
   q=p.rsplit('/',1)[0]+'/receipt.json'
   a,b=fetch(p),fetch(q)
   assert git(a)==index[p] and git(b)==index[q]
   j=json.loads(b); assert j['key']['source']==sha(a)
   (out/f'{m}.lean').write_bytes(a);(out/f'{m}.receipt.json').write_bytes(b)
   return (m,sha(a),p,q)
  except Exception as e: print(m,type(e).__name__,e,file=sys.stderr)
 return (m,'no exact-pinned source+receipt found','','')
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
 for row in pool.map(read,mods):print(*row,sep='\t')
