import json,re,ast,sys
from pathlib import Path
D=json.load(open(sys.argv[1]))
a,b,c,r=map(D.__getitem__,('a','b','c','rank'))
M=D['owner_counts']; A=D['start']; ds=Path(sys.argv[2])
def ls(x): return ast.literal_eval(x.replace('some ','').replace('none','None'))
def output(p): return p.read_text()
for d in D['receivers'][1:]:
 g=d['receiver']; s=len(d['columns']); u=len(d['unit_slots']); n=len(d['bank_specs']); k=b-M[g]
 q=c-s; start=A[g]
 assert s==c-M[g]-M[(g-1)%a]
 f=lambda phase:output(ds/f'PairedCatalogInputA17B76C147{phase}R{g}.lean')
 mid=f('Middle'); tag=f('Tags'); close=f('Receiver')
 assert f'.R{g}\n' in mid and f'.R{g}\n' in tag and f'.R{g}\n' in close
 assert f'frameR{g} : MidFrames 76 mass := catalogFrames massFits massOverlap ({g} : Fin 17)' in mid
 assert f'UnitListOK 798 (start {g}) (mass {g}) {k}' in mid
 assert f'BankOK 798 76 (mass (donor i)) (mass (next (donor i))) {M[g]}' in mid
 assert f'CatalogMiddle roster next frameR{g} ({g} : Fin 17) (Fin {u}) (Fin {n}) (Fin {s})' in mid
 assert f'∀ q : Fin {k}' in tag and f'∀ k : Fin {k}' in tag
 assert f'(s : Fin {s}) (j : Fin {k})' in tag
 assert f'tag_eq_of_readback {g} ' in tag
 assert f'ink) ({g} : Fin 17)' in close
 assert f'middleR{g} tagAgreeR{g} maskR{g}' in close
 inp=output(ds/f'PairedInputA17B76C147R{g}.lean')
 raw=output(ds/f'PairedInputA17B76C147RawR{g}.lean')
 assert f'third (T : Fin {q} ⊕ Fin {s}' in inp
 assert f'(rawLabels s).length={k}' in raw
 numeric=output(ds/f'PilotA17B76C147R{g}Bank.lean')
 assert f'Fin {n}) : BankOK 798 76 (donorMass i) (successorMass i) {M[g]}' in numeric
 for key,before,after in [('table','def spec','def receipt'),('order','def receipt','def rawRow'),('raw','def rawRow','def donorMass')]:
  txt=numeric.split(before,1)[1].split(after,1)[0]
  rows=re.findall(r'^  \| (\d+) => (.*)$',txt,re.M)
  if key=='table':
   assert len(rows)==n
   for (i,item),bank in zip(rows,d['bank_specs']):
    data=ls(item.replace('⟨','[').replace('⟩',']'))
    assert data==[ *bank['starts'],bank['w'],bank['u'],bank['v'],bank['o'],bank['i']]
    o=bank['donor']; f=(o+1)%a; t=bank['tailIndex']; cut=D['data'][o][0]
    assert data[:4]==[A[o],A[f],A[g],cut] and f!=g and o!=g
    ev=A[o]+cut+t
    assert ev in [j['e'] for j in d['columns'][bank['slot']]]
    assert t<D['data'][o][1]
    assert bank['v'] and all(t<=x<M[o]-b+M[f] for x in bank['v'])
  elif key=='order':
   assert [ls(it) for _,it in rows]==[bank['order'] for bank in d['bank_specs']]
  else:
   assert [ls(it) for _,it in rows]==[[t['m'] for t in row] for row in d['columns']]
 print(f'R{g:02} pivots={q} seats={s} width={k} unit={u} bank={n}')
