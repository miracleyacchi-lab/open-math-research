"""Apply floor lane exact arithmetic generator to FA only, no rank or Lean.
Positive w is rechecked against all literal lanes in the imported solver.
Failure does not prove nonhit. The imported source is not modified.
"""
import os, sys, csv, json, importlib.util, pathlib, hashlib, collections
p=pathlib.Path(__file__).resolve().parent
root=pathlib.Path(os.environ.get('H3_RESTORE_WORKSPACE',p.parent))
source=root/'h3-dot-fb-lead/fb_dp29_candidate.py'
spec=importlib.util.spec_from_file_location('fb_dp29_candidate',source)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
data=json.loads((p/'FA-Batch38-survivors.json').read_text())
rows=[];left=[];counts=collections.Counter()
for v in data:
 a,b,c,r,*_=v
 assert 13<=a<=24 and a<=b<=64
 assert m.expected(a,b,c)==r
 z=m.best(a,b,c)
 if z is None:left.append(v);continue
 k,w=z
 y=[(w>>(11*i))%2048 for i in range(a)]
 assert m.exact_fast(a,b,c,k,y)
 rows.append(v+[k,str(w)])
 counts['k'+str(k)]+=1
with (p/'FA-DP29-positive.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['a','b','cHigh','r','E','L','cLow','gcd(a,r)','k','w']);w.writerows(rows)
(p/'FA-DP29-left.json').write_text(json.dumps(left,separators=(',',':')))
print(json.dumps(dict(n=len(data),positive=len(rows),left=len(left),counts=dict(counts),sourceSHA=hashlib.sha256(source.read_bytes()).hexdigest(),first=rows[:10]),indent=2))
