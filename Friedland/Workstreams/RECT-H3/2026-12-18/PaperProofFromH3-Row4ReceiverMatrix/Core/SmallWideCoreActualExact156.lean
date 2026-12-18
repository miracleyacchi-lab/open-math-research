import SmallWideCoreActualArc156

namespace RectangularH3.FortyEight.SmallWide
open Matrix Module Submodule
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p : ℕ}

theorem core_native_card156 (D : Blocks149 n q R p)
    (hRad : LinearIndependent ℂ (literalRadial149 D))
    (hKer : LinearMap.ker (coreQuotient152 D) = span ℂ (Set.range (literalRadial149 D)))
    (hSurj : Function.Surjective (coreQuotient152 D)) :
    Fintype.card (Label149 R) + Fintype.card (Out149 q) = Fintype.card (PairIndex156 n p) := by
  have h := (coreQuotient152 D).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hSurj,finrank_top,hKer,finrank_span_eq_card hRad,add_comm] at h
  simpa [GlobalPair149,PairIndex156,Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype,Fintype.card_prod, Nat.mul_comm] using h

theorem core_actual_kernel156 (D : Blocks149 n q R p)
    (hRad : LinearIndependent ℂ (literalRadial149 D))
    (hKer : LinearMap.ker (coreQuotient152 D) = span ℂ (Set.range (literalRadial149 D)))
    (hSurj : Function.Surjective (coreQuotient152 D))
    (M : Matrix (Out149 q) (PairIndex156 n p) ℂ)
    (A : Matrix (PairIndex156 n p) (Label149 R) ℂ)
    (hMA : M * A = 0) (hM : Function.Surjective M.mulVec)
    (hA : Function.Surjective Aᵀ.mulVec) :
    LinearMap.ker M.mulVecLin = span ℂ (Set.range Aᵀ.row) := by
  classical
  obtain ⟨J,hJ⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA
  have hJA : Jᵀ * A = 1 := by simpa using congrArg Matrix.transpose hJ
  have hInj : Function.Injective A.mulVec := by
    intro u v he
    have hh := congrArg (fun t => Jᵀ.mulVec t) he
    simpa only [Matrix.mulVec_mulVec,hJA,Matrix.one_mulVec] using hh
  have ha : LinearIndependent ℂ Aᵀ.row := Matrix.mulVec_injective_iff.mp hInj
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨l,rfl⟩
    apply LinearMap.mem_ker.mpr
    have he := congrArg (fun Z : Matrix (Out149 q) (Label149 R) ℂ => Z.mulVec (Pi.single l 1)) hMA
    rw [← Matrix.mulVec_mulVec,Matrix.mulVec_single_one,Matrix.zero_mulVec] at he
    exact he
  · have hh := M.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective M.mulVecLin from hM),
      finrank_top] at hh
    rw [finrank_span_eq_card ha]
    simp only [Module.finrank_fintype_fun_eq_card] at hh
    have hcard := core_native_card156 D hRad hKer hSurj
    omega

#print axioms core_actual_kernel156
end
end RectangularH3.FortyEight.SmallWide
