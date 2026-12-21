from pathlib import Path
import numpy as np
from hashlib import sha256
out=Path(__file__).resolve().parent
p=Path('h3-publish-1445/CoordinateCandidate/D8-coordinate-seed1.npz')
assert sha256(p.read_bytes()).hexdigest()=='4b9a56f970f9107ad605e79feab3933048bd2b1b6452368afbda6bc62503d839'
a=np.load(p)
r=np.load('h3-publish-1522/Mixed/D8-small-donor-eliminated.npz')
def pack(xs,n):return hex(sum(int(v)<<(n*i) for i,v in enumerate(xs.flat)))
s='''import D8ArmH1552
import D8GaleRepresentatives1353
import GaleDonorElimination1522

namespace RectangularH3.D8Coordinate.Small1552
open Matrix Gale
noncomputable section
abbrev Dt := Fin 2
abbrev Ot := Fin 12
abbrev Et := Fin 57
abbrev Gt := Fin 8
abbrev Qt := Fin 49

private def pTab : Nat := @P@
private def rTab : Nat := @R@
def word (t w i : Nat) : Nat := (t >>> (w*i)) % 2^w
def mark (x : Dt ⊕ Ot) : Fin 57 :=
  Fin.castLE (by decide : 14 ≤ 57) (finSumFinEquiv x)
def Hnat (x : Dt ⊕ Ot) (e : Et) (k : Gt) : Nat :=
  D8Arm1552.hnat (mark x) e k
def H (x : Dt ⊕ Ot) : Matrix Et Gt GaleF1422 := D8Arm1552.sharedH (mark x)
abbrev L := RectangularH3.Case3aD8Gale.L2
def pi (d : Dt) (g : Gt) : Et := Fin.ofNat 57 (word pTab 6 (8*d.val+g.val))
def eta (d : Dt) (q : Qt) : Et := Fin.ofNat 57 (word rTab 6 (49*d.val+q.val))

theorem hL : ∀ d e : Dt, L d (.inl e) = if e=d then 1 else 0 := by decide +kernel
theorem hPi : ∀ (d : Dt) (g k : Gt), H (.inl d) (pi d g) k = if k=g then 1 else 0 := by decide +kernel
theorem split_pi_eta : ∀ d : Dt, Function.Bijective (Sum.elim (pi d) (eta d)) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel
theorem cast_Hnat (x : Dt ⊕ Ot) (e : Et) (k : Gt) :
    (Hnat x e k : ZMod 1009) = H x e k := rfl
#print axioms hL
#print axioms hPi
#print axioms split_pi_eta
#print axioms cast_Hnat
end
end RectangularH3.D8Coordinate.Small1552
'''
for k,v in [('L',pack(a['L2'],10)),('P',pack(r['picks'],6)),('R',pack(r['rest'],6))]:s=s.replace('@'+k+'@',v)
(out/'D8SmallMixedData1552.lean').write_text(s)
