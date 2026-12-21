from pathlib import Path
import sys,re,numpy as np,time
o=Path(__file__).resolve().parent;r,rr=map(int,sys.argv[1:3]); z=time.monotonic()
m=(rr+7)//8
assert 33<=r<rr<=96 and 1<=m<=12
l=o.parent.parent; A=np.load(l/'h3-publish-1522/Mixed/D8-small-donor-eliminated.npz')
a=np.load(l/'h3-publish-1445/CoordinateCandidate/D8-coordinate-seed1.npz')
U=A['I'][r:rr].reshape(-1,2,49); H=a['local_H'][:14]; L=a['L2']; pi=A['picks']; eta=A['rest']
V=np.array([[(-u[d]@H[d,eta[d]])%1009 for d in range(2)] for u in U])
Q=[]
for row,u,v in zip(range(r,rr),U,V):
 for t in range(m):
  w=L[:,t+2]
  mass=sum((w[d]*u[d]%1009)@H[t+2,eta[d]]+(w[d]*v[d]%1009)@H[t+2,pi[d]] for d in range(2))
  assert np.all(mass%1009==(np.arange(8)+8*t==row))
  Q.extend(mass//1009)
def pack(v,n):return hex(sum(int(x)<<(n*i) for i,x in enumerate(v)))
ns='PrefixR'+str(r)+'To'+str(rr)+'M'+str(m)
stem='D8SmallFold'+ns+'1828'
s=(l/'h3-publish-1624/D8Mixed/D8SmallFoldR0M0To121624.lean').read_text().replace('R0M0',ns)
for k,v in [('u',pack(U.flat,10)),('v',pack(V.flat,10)),('q',pack(Q,19))]:
 s=re.sub(rf'(def {k}Tape : Nat := )\S+',rf'\g<1>{v}',s)
for name in ['leftRow','vWeight','target','quotient','aNat','vCast','aCast','packedD0','folded_matches_target1522']:
 s=re.sub(rf'\b{name}(?= )',name+' r',s)
s=s.replace('theorem vCast r : ∀ d g,',f'theorem vCast (r : Fin {rr-r}) : ∀ d g,')
for name in ['leftRow','vWeight','target','quotient','aNat','aCast','packedD0','folded_matches_target1522']:
 s=s.replace(name+' r (',f'{name} (r : Fin {rr-r}) (',1)
s=s.replace('(49*i.1.val+i.2.val)','(98*r.val+49*i.1.val+i.2.val)').replace('(8*d.val+g.val)','(16*r.val+8*d.val+g.val)').replace('(8*t.val+k.val)',f'({m*8}*r.val+8*t.val+k.val)').replace('8*t.val+k.val=0',f'8*t.val+k.val={r}+r.val')
s=s.replace('theorem lPos : ∀ (d : Dt) (t : Ot), 0 ≤ L d (.inr t) := by decide +kernel','theorem lPos (d : Dt) (t : Ot) : 0 ≤ L d (.inr t) := by exact Int.natCast_nonneg _')
s=s.replace('eta d q) g) := by decide +kernel','eta d q) g) := by fin_cases r <;> decide +kernel')
s=s.replace('  fin_cases b <;> decide +kernel','  fin_cases r <;> fin_cases b <;> decide +kernel')
s=s.replace('b : Fin 12',f'b : Fin {m}')
if rr-r == 1:
 s=s.replace('fin_cases r <;> ', 'fin_cases r; ')
if any((o/'log'/f'{stem}{tail}.accepted').exists() for tail in ('','Entry')):
 raise SystemExit('Already accepted; original proof source left untouched')
(o/(stem+'.lean')).write_text(s)
s=(l/'h3-publish-1624/D8Mixed/D8SmallFoldR0M0To121624Entry.lean').read_text().replace('D8SmallFoldR0M0To121624',stem).replace('R0M0',ns)
s=s.replace('d8_inverse_row0_mark0to12_1624',f'd8_inverse_rows{r}to{rr}_1624').replace(f'theorem d8_inverse_rows{r}to{rr}_1624 (b',f'theorem d8_inverse_rows{r}to{rr}_1624 (r : Fin {rr-r}) (b')
for name in ['leftRow','vWeight','aNat','folded_matches_target1522']:
 s=re.sub(rf'\b{name}(?= )',name+' r',s)
s=s.replace('vCast d t k','(vCast r) d t k').replace('8*t.val+k.val=0',f'8*t.val+k.val={r}+r.val')
s=s.replace('b : Fin 12',f'b : Fin {m}')
s += f'''
namespace RectangularH3.D8Coordinate.Small1552
open Gale Matrix {ns}
open scoped BigOperators
noncomputable section

theorem d8_inverse_required_rows{r}to{rr}_1828 (i : Fin {rr-r}) (t : Ot) (k : Gt)
    (h : 8*t.val+k.val ≤ {r}+i.val) :
    (∑ j : Dt × Qt, (leftRow i j : ZMod 1009) * donorReduced1522 L H pi eta j (t,k)) =
    if 8*t.val+k.val={r}+i.val then 1 else 0 := by
  have ht : t.val < {m} := by omega
  have hc : (⟨0+(⟨t.val, ht⟩ : Fin {m}).val, by omega⟩ : Ot) = t := by
    apply Fin.ext
    simp
  simpa only [hc, Nat.zero_add] using d8_inverse_rows{r}to{rr}_1624 i ⟨t.val, ht⟩ k

#print axioms d8_inverse_required_rows{r}to{rr}_1828
end
end RectangularH3.D8Coordinate.Small1552
'''
(o/(stem+'Entry.lean')).write_text(s)
print(stem,time.monotonic()-z)
