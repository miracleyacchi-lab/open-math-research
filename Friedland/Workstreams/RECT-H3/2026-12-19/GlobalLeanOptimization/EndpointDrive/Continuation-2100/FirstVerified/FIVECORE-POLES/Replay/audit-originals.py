"""Compare the fixed calculations against the archived scripts, not the emitter."""
import contextlib,hashlib,io,json,sys
from pathlib import Path
w=Path(sys.argv[1])
five=json.loads((w/'generated/fivecore.json').read_text())
poles=json.loads((w/'generated/poles.json').read_text())
def original(m,pin):
 s=(w/'original'/f'{m}.py.pin').read_bytes()
 assert hashlib.sha1(f'blob {len(s)}\0'.encode()+s).hexdigest()==pin
 assert (w/'original'/f'{m}.py').read_bytes()==s+b'\n'
 o={'__name__':m+'_pinned'}
 exec(s,o)
 return o
def hook(o):
 ranks=[]; entries=[]; oldrank=o['rank']; oldnull=o['null']
 def rank(a): ranks.append([r[:] for r in a]);return oldrank(a)
 def null(a): entries.append([r[:] for r in a]);return oldnull(a)
 o['rank']=rank;o['null']=null
 return ranks,entries
o=original('fivecore','d9b694455ba0d4426a1f57920e51920c819e56de')
ranks,entries=hook(o)
groups={'A':(1,2),'Bp':(2,5),'C':(1,3)}
def tensor(x,y):return [a*b%1009 for a in x for b in y]
def reduce(M):return [[x%1009 for x in r] for r in M]
for k,d in five.items():
 a,b=k.removeprefix('same'),k.removeprefix('same')
 if k.startswith('diff'):
  remain=k[4:]
  a=next(s for s in groups if remain.startswith(s))
  b=remain[len(a):]
 ranks.clear();entries.clear()
 with contextlib.redirect_stdout(io.StringIO()):o['trial'](groups[a],groups[b],d['same'])
 assert ranks[-1]==d['originalModMatrix'],k
 src=[tensor(x,y) for x,y in d['source']['products']]
 dst=[tensor(x,y) for x,y in d['target']['products']]
 assert entries==([src] if d['same'] else [src,dst]),k
 n,m,h=d['sourceWidth'],d['targetWidth'],d['targetDim'];r=len(src)
 D=d['target']['pivotDet']%1009
 mult=[D]*(r*m+(r*6 if d['same'] else 0))
 for u in range(n):mult += [1]*h+[D]*(5*m)
 assert d['scaledModMatrix']==[[x*y%1009 for x in v] for y,v in zip(mult,ranks[-1])],k
 print(k,len(ranks[-1]),len(ranks[-1][0]),'exact rows and invertible row scalings')
o=original('poles','393671649a483fad3f1da82b1e92da61645d6648')
ranks,entries=hook(o)
with contextlib.redirect_stdout(io.StringIO()):o['offdiag']()
d=poles['exception']; assert reduce(d['source'])==ranks[0]
assert [tensor(x,y) for x,y in d['targetProducts']]==entries[0]
D=d['target']['pivotDet']%1009
assert d['modMatrix']==[[x*(1 if 10<=i<15 else D)%1009 for x in v] for i,v in enumerate(ranks[-1])]
print('POLES exception 27 25 exact rows and invertible row scalings')
ranks.clear();entries.clear()
with contextlib.redirect_stdout(io.StringIO()):o['reserve']()
d=poles['reserve']; rad=[tensor(x,y) for x,y in d['products']]
assert rad==ranks[0]
for i,q in enumerate(d['augmented']):
 assert q['addedCoordinateIndices']==[j for j in range(48) if j//6==i or j%6==i]
 assert entries[i]==rad+[o['unit'](48,j) for j in q['addedCoordinateIndices']]
 assert reduce(q['quotient'])==[[x*q['pivotDet']%1009 for x in row] for row in o['null'](entries[i])]
print('POLES reserve exact products, six augmented row rosters and six scaled kernel bases')
