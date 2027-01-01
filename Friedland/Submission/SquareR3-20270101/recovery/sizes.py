import json,zipfile
x=json.load(open('direct-checks.json'))
z=zipfile.ZipFile('SquareH2-Recovered.zip'); d=json.loads(z.read('receipts.json')); C=json.load(open('report.json'))['cases']
def closure(k,s):
 if k not in s:
  s.add(k)
  for dep in d[k]['dependencies']:closure(dep,s)
ss=[]
for i in x:
 s=set()
 for p in i['cases']:closure(C[p[1:-1].replace(',','_')]['root'],s)
 ss.append(s)
common=set.intersection(*ss)
size=lambda k:z.getinfo('proof/'+k+'.lean').file_size
a=dict(common={k:size(k) for k in sorted(common)},targets=[dict(cases=i['cases'],noncommon_bytes=sum(map(size,s-common))) for s,i in zip(ss,x)])
open('sizes.json','w').write(json.dumps(a,indent=2))
print(sum(q['noncommon_bytes']>1850*1024 for q in a['targets']))
