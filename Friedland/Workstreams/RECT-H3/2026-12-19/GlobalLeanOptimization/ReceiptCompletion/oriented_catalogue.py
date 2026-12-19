"""Emit once-per-format dossiers for the new orientation overlap (not a
replacement for the parameter-level theorem). Each row receives Lean guards."""
import sys,pathlib,runpy
src=pathlib.Path(sys.argv[1])
s=src.read_text()
n={}
exec(s[:s.index('C=Counter()')],n)
ok=n['ok']
rows={'pos':[],'hall':[]}
for a in range(25,48):
 for b in range(a,4*a):
  L=a+b-2
  for t in range(5,L-5):
   c=L+t; E=a*b*L//(2*L+t); r=a*b-E
   if r%a==0 or r%b==0 or ok(a,b,c,r,False): continue
   j=1
   while j+1<a and (j+1)*(L-j)<=E: j+=1
   B='pos' if E<=j*L else 'hall' if t*(t+a+3)<=2*(a-7)*L else 'paired'
   if B not in rows: continue
   if ok(b,a,c,r,False):rows[B].append((a,b,c,'true','true'))
   elif ok(a,b,c,r):rows[B].append((a,b,c,'false','false'))
   elif ok(b,a,c,r):rows[B].append((a,b,c,'true','false'))
assert [len(rows[x]) for x in ('pos','hall')]==[504,11]
p=pathlib.Path(sys.argv[2])
base='''import CenteredCanonicalOrient
namespace RectangularH3.Packet.OrientedCatalogue

abbrev Row := Nat × Nat × Nat × Bool × Bool

def geometricCheck (a b c : Nat) (eight : Bool) : Bool :=
  let r := expected a b c
  let q := r/a
  if eight then
    decide (∀ x y z : Bool, PrimaryCut b c r (q+x.toNat) (q+y.toNat) (q+z.toNat))
  else
    decide (∀ i : Fin a, PrimaryCut b c r
      (countAt a r (finRotate a (finRotate a i)).val)
      (countAt a r (finRotate a i).val) (countAt a r i.val))

theorem geometricCheck_sound {a b c : Nat} {eight : Bool}
    (h : geometricCheck a b c eight=true) : CanonicalPrimary a b c := by
  cases eight
  · simp only [geometricCheck, Bool.false_eq_true, if_false, decide_eq_true_eq] at h
    exact h
  · simp only [geometricCheck, if_true, decide_eq_true_eq] at h
    exact canonical_primary_of_two_size h

def checkRow (u : Row) : Bool :=
  let (a,b,c,sw,eight) := u
  decide (4≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1)) &&
  (if sw then geometricCheck b a c eight else geometricCheck a b c eight)

theorem checkRow_grid (u : Row) (h : checkRow u=true) :
    GridSpan u.1 u.2.1 u.2.2.1 (expected u.1 u.2.1 u.2.2.1) := by
  obtain ⟨a,b,c,sw,eight⟩ := u
  cases sw
  · simp only [checkRow, Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
    exact centered_grid_of_oriented_canonical ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2⟩
      (Or.inl (geometricCheck_sound h.2))
  · simp only [checkRow, if_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact centered_grid_of_oriented_canonical ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2⟩
      (Or.inr (geometricCheck_sound h.2))

#print axioms checkRow_grid
end RectangularH3.Packet.OrientedCatalogue
'''
(p/'CenteredOrientedCatalogueBase.lean').write_text(base)
mods=[]
for tag,data in rows.items():
 for i in range(0,len(data),80):
    block=tag+f'{i//80:02}';name='CenteredOriented'+block.title()
    mods.append(name)
    lit=', '.join('('+','.join(map(str,x))+')' for x in data[i:i+80])
    (p/(name+'.lean')).write_text(f'''import CenteredOrientedCatalogueBase
namespace RectangularH3.Packet.OrientedCatalogue
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
def rows_{block} : List Row := [{lit}]
theorem rows_ok_{block} : rows_{block}.all checkRow=true := by decide +kernel
theorem rows_grid_{block} (u : Row) (h : u∈rows_{block}) :
    GridSpan u.1 u.2.1 u.2.2.1 (expected u.1 u.2.1 u.2.2.1) :=
  checkRow_grid u (List.all_eq_true.mp rows_ok_{block} u h)
#print axioms rows_grid_{block}
end RectangularH3.Packet.OrientedCatalogue
''')
print('CenteredCanonicalOrient CenteredOrientedCatalogueBase '+' '.join(mods))
