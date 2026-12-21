import HigherRetainedPrescribedPlanes1139

namespace RectangularH3.LowDeficit
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal
open Module LinearMap

private theorem higher_range_le_of_coordinate_columns1139
    {D W : Type*} [Fintype D] [DecidableEq D] [AddCommGroup W] [Module ℂ W]
    (L : (D → ℂ) →ₗ[ℂ] W) (S : Submodule ℂ W)
    (h : ∀ j, L (Pi.single j 1) ∈ S) : LinearMap.range L ≤ S := by
  rw [LinearMap.range_le_iff_comap, ← top_le_iff, ← (Pi.basisFun ℂ D).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change L ((Pi.basisFun ℂ D) j) ∈ S
  simpa only [Pi.basisFun_apply] using h j

noncomputable section

/-- The physical value of a retained cell in the literal radial quotient
coordinates. Both views of the crossed cell read this one value. -/
def higherRetainedFromRaw {H I J W : Type*} {a b : ℕ}
    [AddCommGroup W] [Module ℂ W]
    (ex : H ⊕ I ≃ Fin a) (ey : H ⊕ J ≃ Fin b) (Φ : Pair a b →ₗ[ℂ] W) :
    HigherRetainedRecordCells H I J → W :=
  Sum.elim
    (fun (i,j) => Φ (radial (Pi.single (ex (.inl i)) 1) (Pi.single (ey (.inr j)) 1)))
    (Sum.elim
      (fun (i,j) => Φ (radial (Pi.single (ex (.inr i)) 1) (Pi.single (ey (.inl j)) 1)))
      (fun q => Φ (radial (Pi.single (ex (.inl q.val.1)) 1) (Pi.single (ey (.inl q.val.2)) 1))))

/-- The same finite retained data span each original pair tangent in
the same quotient. The missing diagonal is exactly the killed radial
of that mark; all non-diagonal directions remain literal cells. -/
theorem higher_retained_coordinate_readback1139
    {H I J W : Type*} {a b r : ℕ} [AddCommGroup W] [Module ℂ W]
    (ex : H ⊕ I ≃ Fin a) (ey : H ⊕ J ≃ Fin b)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (mark : H ↪ Fin r)
    (Φ : Pair a b →ₗ[ℂ] W) (hRad : radialSpan x y = LinearMap.ker Φ)
    (hx : ∀ i, x (mark i) = Pi.single (ex (.inl i)) 1)
    (hy : ∀ i, y (mark i) = Pi.single (ey (.inl i)) 1) :
    ∀ i, Submodule.span ℂ (Set.range
      (higherRetainedFromRaw ex ey Φ ∘ higherRetainedIncidentCell i)) =
      (LinearMap.range (pairDLinear (x (mark i)) (y (mark i)))).map Φ := by
  classical
  intro i
  let Xk : Fin a → ℂ := Pi.single (ex (.inl i)) 1
  let Yk : Fin b → ℂ := Pi.single (ey (.inl i)) 1
  let R := higherRetainedFromRaw ex ey Φ
  let S := Submodule.span ℂ (Set.range (R ∘ higherRetainedIncidentCell i))
  let L := Φ.comp (pairDLinear Xk Yk)
  let U := L.comp (LinearMap.inl ℂ (Fin a → ℂ) (Fin b → ℂ))
  let V := L.comp (LinearMap.inr ℂ (Fin a → ℂ) (Fin b → ℂ))
  have hU (u : Fin a → ℂ) : U u = Φ (radial u Yk) := by
    change Φ (pairD Xk u Yk 0) = _
    congr 1
    funext j k
    simp [pairD,radial]
  have hV (v : Fin b → ℂ) : V v = Φ (radial Xk v) := by
    change Φ (pairD Xk 0 Yk v) = _
    congr 1
    funext j k
    simp [pairD,radial]
  have hDiag : Φ (radial Xk Yk) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← hRad,show Xk = x (mark i) from (hx i).symm,
      show Yk = y (mark i) from (hy i).symm]
    exact Submodule.subset_span ⟨mark i,rfl⟩
  have hUR : LinearMap.range U ≤ S := by
    apply higher_range_le_of_coordinate_columns1139
    intro z
    obtain ⟨q,rfl⟩ := ex.surjective z
    rw [hU]
    rcases q with (j|j)
    · by_cases h : j=i
      · subst j
        change Φ (radial Xk Yk) ∈ S
        rw [hDiag]
        exact S.zero_mem
      · let q : HigherIncidentCross H i := ⟨⟨(j,i),h⟩,Or.inr rfl⟩
        exact Submodule.subset_span ⟨.inr q,rfl⟩
    · exact Submodule.subset_span ⟨.inl (.inr j),rfl⟩
  have hVR : LinearMap.range V ≤ S := by
    apply higher_range_le_of_coordinate_columns1139
    intro z
    obtain ⟨q,rfl⟩ := ey.surjective z
    rw [hV]
    rcases q with (j|j)
    · by_cases h : j=i
      · subst j
        change Φ (radial Xk Yk) ∈ S
        rw [hDiag]
        exact S.zero_mem
      · let q : HigherIncidentCross H i := ⟨⟨(i,j),Ne.symm h⟩,Or.inl rfl⟩
        exact Submodule.subset_span ⟨.inr q,rfl⟩
    · exact Submodule.subset_span ⟨.inl (.inl j),rfl⟩
  rw [hx i,hy i,← LinearMap.range_comp]
  change S = LinearMap.range L
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨((j|j)|q),rfl⟩
    · refine ⟨(0,Pi.single (ey (.inr j)) 1),?_⟩
      exact hV _
    · refine ⟨(Pi.single (ex (.inr j)) 1,0),?_⟩
      exact hU _
    · rcases q.property with h|h
      · refine ⟨(0,Pi.single (ey (.inl q.val.val.2)) 1),?_⟩
        change V (Pi.single (ey (.inl q.val.val.2)) 1) =
          Φ (radial (Pi.single (ex (.inl q.val.val.1)) 1) (Pi.single (ey (.inl q.val.val.2)) 1))
        rw [hV,h]
      · refine ⟨(Pi.single (ex (.inl q.val.val.1)) 1,0),?_⟩
        change U (Pi.single (ex (.inl q.val.val.1)) 1) =
          Φ (radial (Pi.single (ex (.inl q.val.val.1)) 1) (Pi.single (ey (.inl q.val.val.2)) 1))
        rw [hU,h]
  · rintro _ ⟨⟨u,v⟩,rfl⟩
    have he : L (u,v) = U u + V v := by
      change L (u,v) = L (u,0) + L (0,v)
      rw [← map_add]
      simp
    rw [he]
    exact S.add_mem (hUR (LinearMap.mem_range_self U u)) (hVR (LinearMap.mem_range_self V v))

#print axioms higher_retained_coordinate_readback1139
end
end RectangularH3.LowDeficit
