import PaperCellIncidenceCost76

/-! Linear core of the fixed-mark derivative count. The geometric claim
that every supported right hand side lies in the range is a separate input. -/
namespace RectangularH3.Paper
open Module
variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem lift_preimage_finrank78 (F : V →ₗ[K] W) (P : Submodule K W)
    (hP : P ≤ LinearMap.range F) :
    finrank K (P.comap F) = finrank K (LinearMap.ker F) + finrank K P := by
  let A : P.comap F →ₗ[K] P :=
    (F.comp (P.comap F).subtype).codRestrict P (fun v => v.property)
  have hA : Function.Surjective A := by
    intro p
    obtain ⟨v,hv⟩ := hP p.property
    refine ⟨⟨v, ?_⟩, Subtype.ext hv⟩
    change F v ∈ P
    rw [hv]
    exact p.property
  let B : LinearMap.ker F →ₗ[K] LinearMap.ker A := {
    toFun v := ⟨⟨v, by change F v ∈ P; rw [v.property]; exact P.zero_mem⟩,
      by apply Subtype.ext; exact v.property⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hBi : Function.Injective B := by
    intro x y h
    exact Subtype.ext (congrArg (fun t : LinearMap.ker A => (t.val.val : V)) h)
  have hBs : Function.Surjective B := by
    intro x
    refine ⟨⟨x.val.val, ?_⟩, ?_⟩
    · exact congrArg Subtype.val x.property
    · apply Subtype.ext
      apply Subtype.ext
      rfl
  have hB := LinearEquiv.finrank_eq (LinearEquiv.ofBijective B ⟨hBi,hBs⟩)
  have h := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hA, finrank_top, ← hB, Nat.add_comm] at h
  exact h.symm

#print axioms lift_preimage_finrank78
end RectangularH3.Paper
