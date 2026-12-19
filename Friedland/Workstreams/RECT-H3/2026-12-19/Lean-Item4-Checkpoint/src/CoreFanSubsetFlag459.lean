import CoreFanWeightedFlagMatrix382
import CoreFanContactRelabel457

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Contact RectangularH3.Projective.MotionLift
noncomputable section

def subsetFlagMatrix459 {a b c r d : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ)
    (A : Matrix (Fin d) (Fin a × Fin b) (MvPolynomial σ ℂ))
    (U : Finset (Fin r)) :
    Matrix (Fin d ⊕ (Fin r × PairArm300 a b)) (Fin a × Fin b) (MvPolynomial σ ℂ) :=
  Matrix.of fun k j => match k with
    | .inl i => A i j
    | .inr (i,u) => if i∈U then extendedPair308 inc i j u else 0

theorem subset_flag_matrix_read459 {a b c r d : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ)
    (A : Matrix (Fin d) (Fin a × Fin b) (MvPolynomial σ ℂ))
    (U : Finset (Fin r)) (x : σ → ℂ) (v : Fin a × Fin b → ℂ) :
    v∈ker ((subsetFlagMatrix459 inc A U).map (eval x)).mulVecLin ↔
      v∈ker (A.map (eval x)).mulVecLin ∧
        ∀ i∈U, fixedPairMatrix364 (literalMarkOf294 (x ∘ inc)) i *ᵥ v=0 := by
  classical
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  have he (i : Fin r) :
      ((extendedPair308 inc i).map (eval x)).transpose =
        fixedPairMatrix364 (literalMarkOf294 (x ∘ inc)) i := by
    have hp : literalMarkPack294 (literalMarkOf294 (x ∘ inc))=x ∘ inc := by
      funext ⟨j,u⟩
      rcases u with u | (u|u) <;> rfl
    rw [extendedPair_eval308,fixedPairMatrix364,hp]
  constructor
  · intro h
    refine ⟨funext fun i => congrFun h (.inl i),?_⟩
    intro i hi
    rw [← he i]
    funext u
    have hh := congrFun h (.inr (i,u))
    simpa only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,subsetFlagMatrix459,
      Matrix.map_apply,Matrix.of_apply,hi,if_true,Matrix.transpose_apply,Pi.zero_apply] using hh
  · rintro ⟨hA,hB⟩
    funext k
    rcases k with i | ⟨i,u⟩
    · exact congrFun hA i
    · by_cases hi : i∈U
      · have h := congrFun (hB i hi) u
        rw [← he i] at h
        simpa only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,subsetFlagMatrix459,
          Matrix.map_apply,Matrix.of_apply,hi,if_true,Matrix.transpose_apply,Pi.zero_apply] using h
      · simp [Matrix.mulVec,dotProduct,subsetFlagMatrix459,hi]

theorem same_card_has_relabel459 {I : Type*} [Fintype I] [DecidableEq I]
    (U V : Finset I) (h : U.card=V.card) :
    ∃ π : Equiv.Perm I, ∀ i, i∈U ↔ π i∈V := by
  classical
  have hc : Fintype.card U=Fintype.card V := by simpa only [Fintype.card_coe] using h
  let e : U ≃ V := Fintype.equivOfCardEq hc
  let π := e.extendSubtype
  refine ⟨π,fun i => ?_⟩
  constructor
  · intro hU
    have hπ : π i=(e ⟨i,hU⟩).val := Equiv.extendSubtype_apply_of_mem e i hU
    rw [hπ]
    exact (e ⟨i,hU⟩).property
  · intro hV
    let j : U := e.symm ⟨π i,hV⟩
    have hπ : π j.val=(e j).val := Equiv.extendSubtype_apply_of_mem e j.val j.property
    have hs : π j.val=π i := hπ.trans (congrArg Subtype.val (e.apply_symm_apply ⟨π i,hV⟩))
    exact (π.injective hs) ▸ j.property

#print axioms subset_flag_matrix_read459
#print axioms same_card_has_relabel459
end
end RectangularH3.FortyEight.SmallWide
