"""Read-only transitive path planning, not a Lean acceptance substitute."""
from pathlib import Path
import csv, hashlib, json, re, sys
r=Path.cwd(); q=r/'h3-dispatch-1140'; d=r/'h3-early-1140'
if len(sys.argv)>1: q=Path(sys.argv[1])
def digest(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def norm(i):return i.replace('.','/')+'.olean'
wr=csv.writer(sys.stdout,delimiter='\t',lineterminator='\n')
wr.writerow(['consumer','original_or_probe','raw_source_sha256','import','pin_or_missing','selection_first_path'])
for t in sorted([* (q/'inbox').glob('early-*.json'),* (q/'inbox').glob('centered-*.json')]):
 x=json.loads(t.read_text()); m=x['module']; src=Path(x['stage'])/(m+'.lean')
 for i in re.findall(r'^import (\S+)',src.read_text(),re.M):
  qpaths=[Path(p)/(norm(i)) for p in x['lean_path'].split(':')]
  sel=next((p for p in qpaths if p.is_file()),None)
  flag='split-isolated-probe' if m.startswith('ThirdSplit') else 'frozen-source'
  if sel is None:
   sha='queued dependency' if i in x['deps'] else 'not found'
  else: sha=digest(sel)
  wr.writerow([m,flag,digest(src),i,sha,str(sel.relative_to(r)) if sel and sel.is_relative_to(r) else str(sel or '')])
