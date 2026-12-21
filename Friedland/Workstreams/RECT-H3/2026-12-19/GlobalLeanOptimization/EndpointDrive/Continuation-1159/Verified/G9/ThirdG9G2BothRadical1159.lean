import ThirdG9G2FourVariation1139

namespace RectangularH3.ThirdG9
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

/-- On the double-radical stratum the two evaluated vectors have their own
distinct labels; the four special rows are then identically zero. -/
def g2BothRadicalConstraints (F : X →ₗ[K] Y →ₗ[K] K) :
    X × Y →ₗ[K] LinearMap.range F × LinearMap.range F.flip :=
  F.rangeRestrict.prodMap F.flip.rangeRestrict

theorem g2_both_radical_constraints_kernel_iff (F : X →ₗ[K] Y →ₗ[K] K)
    (x₂ : X) (y : Y) :
    g2BothRadicalConstraints F (x₂,y) = 0 ↔ F x₂ = 0 ∧ F.flip y = 0 := by
  change (F.rangeRestrict x₂, F.flip.rangeRestrict y) = (0,0) ↔ _
  constructor
  · intro h
    exact ⟨congrArg (fun p : LinearMap.range F × LinearMap.range F.flip =>
      (p.1 : Y →ₗ[K] K)) h,
      congrArg (fun p : LinearMap.range F × LinearMap.range F.flip =>
      (p.2 : X →ₗ[K] K)) h⟩
  · rintro ⟨hx, hy⟩
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)

theorem g2_four_rows_zero_of_both_radical (F : X →ₗ[K] Y →ₗ[K] K)
    (x₀ x₁ x₂ : X) (y z : Y) (h : g2BothRadicalConstraints F (x₂,y) = 0) :
    g2FourRows F (x₀,x₁,x₂,y,z) = 0 := by
  obtain ⟨hx,hy⟩ := (g2_both_radical_constraints_kernel_iff F x₂ y).mp h
  have hrs (x : X) : F x y = 0 := congrArg (fun L : X →ₗ[K] K => L x) hy
  simp [g2FourRows, hx, hrs]

theorem g2_both_radical_constraints_surj (F : X →ₗ[K] Y →ₗ[K] K) :
    Function.Surjective (g2BothRadicalConstraints F) := by
  rintro ⟨u,v⟩
  obtain ⟨x,hx⟩ := LinearMap.mem_range.mp u.property
  obtain ⟨y,hy⟩ := LinearMap.mem_range.mp v.property
  exact ⟨(x,y),Prod.ext (Subtype.ext hx) (Subtype.ext hy)⟩

#print axioms g2_both_radical_constraints_kernel_iff
#print axioms g2_four_rows_zero_of_both_radical
#print axioms g2_both_radical_constraints_surj
end RectangularH3.ThirdG9
