import GaleCells
import NodalDual

/-! The third factors for sparse dual relations are actual owner basis
columns and donor sums. This avoids any assumption that a rank calculation
on an abstract auxiliary space already represents the tangent map. -/
namespace RectangularH3.Gale
open Nodal
noncomputable section

variable {a b c r : ℕ} {H : Type*} [Fintype H] [DecidableEq H]

def ownerRelation (e : Fin c ⊕ H ≃ Fin r) (w : H → Fin c → ℂ)
    (l : H) (p : Fin r) : ℂ :=
  (e.symm p).elim (w l) (fun k => if k = l then 1 else 0)

def ownerFactors (e : Fin c ⊕ H ≃ Fin r) (w : H → Fin c → ℂ)
    (p : Fin r) (k : Fin c) : ℂ :=
  (e.symm p).elim (fun j => if k = j then 1 else 0) (fun j => -w j k)

omit [Fintype H] [DecidableEq H] in
theorem mix_owner (e : Fin c ⊕ H ≃ Fin r) (w : H → Fin c → ℂ)
    (F : Dual a b c) (k : Fin c) :
    mix (ownerFactors e w (e (.inl k))) F = F k := by
  funext j i
  simp [mix,ownerFactors,ite_mul]

omit [Fintype H] [DecidableEq H] in
theorem mix_donor (e : Fin c ⊕ H ≃ Fin r) (w : H → Fin c → ℂ)
    (F : Dual a b c) (l : H) (j : Fin b) (i : Fin a) :
    mix (ownerFactors e w (e (.inr l))) F j i = -(∑ k, w l k*F k j i) := by
  simp [mix,ownerFactors,Finset.sum_neg_distrib]

theorem owner_span (e : Fin c ⊕ H ≃ Fin r) (w : H → Fin c → ℂ)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (h : GaleDirect id (ownerRelation e w) x y) : ComplexSpan a b c r := by
  apply span_of_dual x y (ownerFactors e w)
  intro F hF
  let G (p : Fin r) := mix (ownerFactors e w p) F
  have hG (l : H) (j : Fin b) (i : Fin a) :
      ∑ p, ownerRelation e w l p * G p j i = 0 := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp [ownerRelation,G,mix_owner,mix_donor,ite_mul]
  have hz := h G hF hG
  funext k
  exact (mix_owner e w F k).symm.trans (hz (e (.inl k)))

#print axioms owner_span
end
end RectangularH3.Gale
