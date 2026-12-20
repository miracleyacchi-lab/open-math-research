import runpy,csv,sys,collections,hashlib
g=runpy.run_path(sys.argv[1])
assert hashlib.sha256(open(sys.argv[1],'rb').read()).hexdigest()==sys.argv[3]
excluded={(13,27),(14,49),(15,31),(18,37)}
with open(sys.argv[2]) as f:
 rows=[x for x in csv.DictReader(f,delimiter='\t') if (int(x['a']),int(x['b'])) not in excluded]
assert len(rows)==383
count=collections.Counter()
for row in rows:
 a,b=map(int,(row['a'],row['b']))
 family=g['early'](a,b,3)
 if not family and g['T3'](a,b,3)=='transport':family='transport'
 if not family and (a,b) in g['joint']:family='joint'
 if not family:
  for v in range(32*a):
   edges=g['fill'](a,b,3,v)
   if edges is not None:break
  assert edges is not None,(a,b)
  g['verify'](a,b,3,edges)
  family='packets'
  count[(family,'variants',v)]+=1
  count[(family,'edge shape',tuple(sorted({(p,typ) for _,_,p,typ in edges})))]+=1
 else:v=''
 count[(family,'total')]+=1
 print(a,b,family,v,sep='\t')
print(dict(count),file=sys.stderr)
