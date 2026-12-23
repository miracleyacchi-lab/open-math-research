import AxisGraphGaleControl1302
import AxisGraphDirect

namespace RectangularH3.AxisGraph
open Nodal Gale
noncomputable section
set_option linter.unusedSectionVars false
variable {I B A G J : Type} [Fintype I] [Fintype B] [Fintype A] [Fintype G] [Fintype J]
variable [DecidableEq B] [DecidableEq A] [DecidableEq G] [DecidableEq J]
variable (s : I ↪ B) (p : B ⊕ A → G) (r : G → B)

/-- Actual common rank-one pair witnesses for an arbitrary number of Gale
rows. Only the coloured integer capacity remains; no independent normal
subspaces or separate per-colour physical pair configurations are assumed. -/
theorem gale_of_slots1302 (hc : GaleCapacity (J:=J) (realMarks s A) p) :
    ∃ Γ : J → I → ℂ, ∃ x : Label p r → Row A → ℂ, ∃ y : Label p r → B → ℂ,
      GaleDirect (labelMarks s p r) Γ x y := by
  let e := Fintype.equivFin (B ⊕ A)
  let v (q : B ⊕ A) : ℂ := ((e q).val+1 : ℕ)
  have hv : Function.Injective v := fun _ _ h =>
    e.injective (Fin.ext (Nat.succ.inj (Nat.cast_injective h)))
  have hn (q : B ⊕ A) : v q ≠ 0 := by
    intro h
    exact Nat.succ_ne_zero _ (Nat.cast_injective (show ((e q).val+1 : ℕ) = ((0 : ℕ) : ℂ) from
      h.trans Nat.cast_zero.symm))
  obtain ⟨w,Γ,hw⟩ := gale_simultaneous1302 _ _ v hv hn hc
  refine ⟨Γ,left p r v w,right p r,?_⟩
  intro F h hsum t
  apply ann_zero_of_base hv (h t)
  intro g
  apply hw g (fun i => F i (r g) none) _ (fun row=>hsum row (r g) none) _ t
  · intro i hi
    change p (.inl (s i)) = g at hi
    rw [← hi, ← base_eq (i:=s i) (h i) (s i)]
    exact mark_zero (i:=s i) (h i) _
  · intro row q hq
    refine Eq.trans ?_ (hsum row (read p r q).1 (read p r q).2)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hq]
    rw [read_eq (i:=s i) hv (h i) q,mul_assoc]
    rfl

end
#print axioms gale_of_slots1302
end RectangularH3.AxisGraph
