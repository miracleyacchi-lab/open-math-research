"""Cross-packet content audit for the Upper35 series.

Usage: python3 validate_series.py /path/to/assembly13to24 /path/to/frozen13 ...
Use precisely the final combination, the U35 shared packet and each row
packet (not prior test assemblies). No filesystem changes are made.
"""
import sys,hashlib,gzip
from pathlib import Path
def sha(x):return hashlib.sha256(x).hexdigest()
def need(x,m):
 if not x:raise ValueError(m)
def table(p):
 seen={}
 for row in p.read_text().splitlines():
  h,f=row.split('  ',1)
  need(Path(f).name==f,'non-flat packet name')
  need(f not in seen,'duplicate filename '+f)
  seen[f]=h
 return seen
def main():
 dirs=[Path(f) for f in sys.argv[1:]]
 need(len(dirs)>1,'pass assembly and row packets')
 top=dirs[0]
 all_inputs=table(top/'ALL_UPPER35_INPUT_SHA256')
 all_binary=table(top/'ALL_UPPER35_BINARY_SHA256')
 all_external=table(top/'ALL_UPPER35_EXTERNAL_INPUT_SHA256')
 all_order=(top/'ALL_UPPER35_ORDER').read_text().splitlines()
 inputs={}; binaries={}; deps={}
 for folder in dirs:
  verified=table(folder/'SHA256SUMS')
  for f,h in verified.items():need(sha((folder/f).read_bytes())==h,'SHA failure '+f)
  local=table(folder/'INPUT_SHA256')
  obj=table(folder/'BINARY_SHA256')
  for f,h in local.items():
   src=folder/f
   need(f not in inputs,'duplicated module '+f)
   parts=sorted(p for p in folder.glob(f+'.gz.part-*') if p.name in verified)
   if parts:
    need([p.name for p in parts]==[f+'.gz.part-%03d'%k for k in range(len(parts))],'chunk gap '+f)
    raw=gzip.decompress(b''.join(p.read_bytes() for p in parts))
   else:
    need(f in verified,'unverified loose module '+f)
    raw=src.read_bytes()
   need(sha(raw)==h,'unpacked mismatch '+f)
   inputs[f]=h
   module=f[:-5]
   deps[module]=[line.split()[1] for line in raw.decode().splitlines() if line.startswith('import ')]
   b=module+'.olean';binaries[b]=obj[b]
  print(sha((folder/'SHA256SUMS').read_bytes()),'sources',len(local))
 need(inputs==all_inputs,'source manifest mismatch')
 need(binaries==all_binary,'object hash manifest mismatch')
 need(set(m+'.lean' for m in all_order)==set(inputs) and len(inputs)==len(all_order),'order set mismatch')
 ext=set();seen=set()
 def visit(m):
  if m in seen:return
  seen.add(m)
  for d in deps[m]:
   if d in deps:visit(d)
   else:ext.add(d+'.lean')
 visit('U35Final')
 need(seen==set(all_order),'not exact target closure')
 need(ext==set(all_external),'missing direct external inputs')
 for i,m in enumerate(all_order):
  for d in deps[m]:
   need(d in all_order[:i] or d+'.lean' in ext,'import order violation: '+d)
 print('PASS exact source closure:',len(inputs),'modules.')
 print('Expected external source names:',', '.join(sorted(ext)))
 print('This verifies storage integrity and names only, not proof validity.')
if __name__=='__main__':main()
