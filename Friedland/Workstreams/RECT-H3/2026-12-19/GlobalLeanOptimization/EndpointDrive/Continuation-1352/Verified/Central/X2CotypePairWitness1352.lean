import X2CotypeCoordinateWitness1352

namespace RectangularH3.X2
open LinearMap Submodule
variable {K : Type*} [Field K] {b m n : ℕ}

private def endCoordinates1352 (h : m ≤ b) : Fin m ↪ Fin b where
  toFun j := ⟨b-m+j.val, by have hj := j.isLt; omega⟩
  inj' := by
    intro j i h
    have e := congrArg Fin.val h
    change b-m+j.val = b-m+i.val at e
    exact Fin.ext (by omega)

private theorem coordinate_basis_range1352 (e : Fin m ↪ Fin b) (j : Fin m) :
    (Pi.basisFun K (Fin b)) (e j) ∈ LinearMap.range (cotypeCoordinateFrame1352 (K:=K) e) := by
  refine ⟨Pi.single j 1,?_⟩
  rw [Pi.basisFun_apply,cotypeCoordinateFrame1352,Fintype.linearCombination_apply_single,one_smul]

/-- Concrete two-owner full-span specialization in the original ambient
dimension. This and the triple witness need not use the same test point. -/
theorem cotype_pair_coordinate_witness1352 (hm : m ≤ b) (hn : n ≤ b)
    (h : b ≤ m+n) :
    ∃ (e : Fin m ↪ Fin b) (f : Fin n ↪ Fin b),
      LinearMap.range (cotypeCoordinateFrame1352 (K:=K) e) ⊔
      LinearMap.range (cotypeCoordinateFrame1352 (K:=K) f) = ⊤ := by
  let e := Fin.castLEEmb hm
  let f := endCoordinates1352 hn
  refine ⟨e,f,?_⟩
  let W := LinearMap.range (cotypeCoordinateFrame1352 (K:=K) e) ⊔
      LinearMap.range (cotypeCoordinateFrame1352 (K:=K) f)
  change W = ⊤
  have hb (i : Fin b) : (Pi.basisFun K (Fin b)) i ∈ W := by
    by_cases hi : i.val < m
    · let j : Fin m := ⟨i.val,hi⟩
      have hj : e j = i := Fin.ext rfl
      rw [← hj]
      exact (show LinearMap.range (cotypeCoordinateFrame1352 (K:=K) e) ≤ W from
        le_sup_left) (coordinate_basis_range1352 e j)
    · let j : Fin n := ⟨i.val-(b-n),by have hiB := i.isLt; omega⟩
      have hj : f j = i := Fin.ext (by
        change b-n+(i.val-(b-n)) = i.val
        omega)
      rw [← hj]
      exact (show LinearMap.range (cotypeCoordinateFrame1352 (K:=K) f) ≤ W from
        le_sup_right) (coordinate_basis_range1352 f j)
  apply top_unique
  calc
    (⊤ : Submodule K (Fin b → K)) = Submodule.span K (Set.range (Pi.basisFun K (Fin b))) :=
      (Pi.basisFun K (Fin b)).span_eq.symm
    _ ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hb i)

#print axioms cotype_pair_coordinate_witness1352
end RectangularH3.X2
