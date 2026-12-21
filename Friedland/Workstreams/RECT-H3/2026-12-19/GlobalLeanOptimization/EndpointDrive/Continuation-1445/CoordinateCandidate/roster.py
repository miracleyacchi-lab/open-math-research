from pathlib import Path
import numpy as np
p=Path(__file__).resolve().parent
z=np.load(p/'BAND-coordinate-seed1.npz',allow_pickle=False)
rows=np.concatenate((z['coordinates'],z['W']))
rho=np.concatenate((z['nonmark_labels'],z['mark_labels']))
f=13*rows[:,1]+rows[:,0]
assert sorted(f)==list(range(169)) and sorted(rho)==list(range(135))
def a(xs):return '#['+','.join(str(int(x)) for x in xs)+']'
s='''import BandCoordinateData1458
import GaleCoordinateComplement1458
namespace RectangularH3.BandCoordinate1458
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
'''
for n,x in [('pts',f),('ipt',np.argsort(f)),('tags',rho),('itags',np.argsort(rho))]:
    s+=f'private def {n} : Array Nat := {a(x)}\n'
s+='''private def fwd (i : Fin 169) : Fin 169 := ⟨pts[i.val]! % 169, Nat.mod_lt _ (by decide)⟩
private def bwd (i : Fin 169) : Fin 169 := ⟨ipt[i.val]! % 169, Nat.mod_lt _ (by decide)⟩
private theorem left : ∀ i, bwd (fwd i) = i := by decide +kernel
private theorem right : ∀ i, fwd (bwd i) = i := by decide +kernel
def e : Fin 118 ⊕ Fin 51 ≃ Fin 13 × Fin 13 :=
  finSumFinEquiv.trans ((Equiv.mk fwd bwd left right).trans (finProdFinEquiv (m := 13) (n := 13)).symm)
private def fTag (i : Fin 135) : Fin 135 := ⟨tags[i.val]! % 135, Nat.mod_lt _ (by decide)⟩
private def gTag (i : Fin 135) : Fin 135 := ⟨itags[i.val]! % 135, Nat.mod_lt _ (by decide)⟩
private theorem leftTag : ∀ i, gTag (fTag i) = i := by decide +kernel
private theorem rightTag : ∀ i, fTag (gTag i) = i := by decide +kernel
def labelEquiv : Fin 118 ⊕ Fin 17 ≃ Fin 135 :=
  finSumFinEquiv.trans (Equiv.mk fTag gTag leftTag rightTag)
theorem retained_cell1458 : ∀ w : Fin 51, e (.inr w) = cell w := by decide +kernel
def rawX : Fin 118 ⊕ Fin 17 → Fin 13 → ℤ
  | .inl q, i => if i = (e (.inl q)).2 then 1 else 0
  | .inr s, i => x s i
def rawY : Fin 118 ⊕ Fin 17 → Fin 13 → ℤ
  | .inl q, j => if j = (e (.inl q)).1 then 1 else 0
  | .inr s, j => y s j
theorem raw_coordinate_zeros1458
    (V : Fin 13 → Fin 13 → ZMod 1009)
    (hv : RectangularH3.Gale.pairZero1422 rawX rawY V) :
    ∀ q, V (e (.inl q)).1 (e (.inl q)).2 = 0 := by
  refine RectangularH3.Gale.pair_zero_on_coordinate_complement1458 e
    (fun r p => rawX r p.1 * rawY r p.2) ?_ rawX rawY (fun _ _ _ => rfl) V hv
  intro q i j
  simp only [rawX,rawY]
  split_ifs <;> simp_all
theorem raw_pair_restriction1458
    (V : Fin 13 → Fin 13 → ZMod 1009)
    (hv : RectangularH3.Gale.pairZero1422 rawX rawY V) :
    Matrix.mulVec (physical : Matrix (Fin 17) (Fin 51) (ZMod 1009))
      (fun w => V (cell w).1 (cell w).2) = 0 := by
  have h := RectangularH3.Gale.pair_zero_on_support1458 e rawX rawY V hv
    (raw_coordinate_zeros1458 V hv)
  have hm :
      (fun (s : Fin 17) (w : Fin 51) => (rawY (.inr s) (e (.inr w)).1 : ZMod 1009) *
        (rawX (.inr s) (e (.inr w)).2 : ZMod 1009) : Matrix (Fin 17) (Fin 51) (ZMod 1009))
      = physical := by
    funext s w
    rw [retained_cell1458]
    simp [rawY,rawX,physical]
  rw [hm] at h
  simpa only [retained_cell1458] using h
#print axioms retained_cell1458
#print axioms raw_coordinate_zeros1458
#print axioms raw_pair_restriction1458
end RectangularH3.BandCoordinate1458
'''
(p/'BandCoordinateRoster1458.lean').write_text(s)
