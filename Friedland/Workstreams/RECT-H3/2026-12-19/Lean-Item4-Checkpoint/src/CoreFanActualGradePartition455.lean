import CoreFanContactGradePartition454
import CoreFanWeightedGradeFilter377

namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap
open scoped TensorProduct

/-- Exact single-grade rank inequality with the selected prefix and the
remaining actual contact labels. The supply of contact planes is the
original sum with the current label omitted, not a resampled basis. -/
theorem actual_contact_grade_partition455
    {K V S I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    (M : Submodule K (V ⊗[K] S)) (next : Submodule K V)
    (D : I → Submodule K S) (P : Set I) (i : I) (hi : i∉P)
    (U : I → Submodule K V) (d : ℕ)
    (hSpan : omittedContact453 D i=⊤)
    (hU : ∀ j∉P, j≠i → d≤finrank K ((U j).map next.mkQ))
    (hPre : ∀ j∈P, ∀ (v : V) (y : D j), v ⊗ₜ[K] (y:S) ∈ M)
    (hOut : ∀ j∉P, j≠i → ∀ (v : U j) (y : D j), (v:V) ⊗ₜ[K] (y:S) ∈ M) :
    let B := ⨆ j : P, D j.val
    finrank K (V ⧸ next)*finrank K B+d*finrank K (S ⧸ B) +
      finrank K ↥(M ⊓ range (next.subtype.rTensor S)) ≤ finrank K M := by
  let O := {j : I // j∉P ∧ j≠i}
  have hs : (⨆ p : P, D p.val) ⊔ (⨆ o : O, D o.val)=⊤ :=
    (contact_prefix_outside_partition454 D P i hi).trans hSpan
  exact fan_weighted_grade_filter377 M next (fun p : P => D p.val) (fun o : O => D o.val)
    (fun o : O => U o.val) d (fun o => hU o.val o.property.1 o.property.2) hs
    (fun p => hPre p.val p.property) (fun o => hOut o.val o.property.1 o.property.2)

#print axioms actual_contact_grade_partition455
end RectangularH3.FortyEight.SmallWide
