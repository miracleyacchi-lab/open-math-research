import CoreFanRawWord307
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section
set_option maxHeartbeats 220000 in
theorem actual_defect_gram_pivot_scratch {a b c r : ℕ}
    (hDefect : ¬ ComplexSpan a b c r) :
    ∃ (d : ℕ) (J : Type) (_ : Fintype J) (η : Fin d ⊕ J ≃ Fiber293 a b c),
      fanRawPolyDen307 (r:=r) η≠0 ∧
      (∀ u : Arm293 a b c r → ℂ, ((literalJacPoly294 a b c r).map (eval u)).rank≤d) ∧
      ∃ u : Arm293 a b c r → ℂ,
        Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix
          _root_.id (η ∘ Sum.inl)).mulVec := by
  classical
  obtain ⟨m,f,hν,hf,hKer,hMax,hSupp⟩ := literal_max_defect293 hDefect
  let A := literalJac293 m
  let d := A.rank
  obtain ⟨v₀,hv₀,_,hi₀⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range A.col)
  let e₀ : Fin d ≃ Fin (finrank ℂ (Submodule.span ℂ (Set.range A.col))) :=
    finCongr (Matrix.rank_eq_finrank_span_cols A)
  let v := v₀ ∘ e₀
  have hi : LinearIndependent ℂ v := hi₀.comp e₀ e₀.injective
  have hv (i : Fin d) : v i ∈ Set.range A.col := hv₀ (e₀ i)
  choose j hj using hv
  have hji : Function.Injective j := by
    intro i l h
    apply hi.injective
    rw [← hj i,← hj l,h]
  let J := {k : Fiber293 a b c // k ∉ Set.range j}
  let η : Fin d ⊕ J ≃ Fiber293 a b c :=
    (Equiv.sumCongr (Equiv.ofInjective j hji) (Equiv.refl J)).trans (Equiv.sumCompl (· ∈ Set.range j))
  have hη (i : Fin d) : η (Sum.inl i)=j i := rfl
  have hCols : Function.Injective (A.submatrix _root_.id (η ∘ Sum.inl)).mulVec := by
    apply Matrix.mulVec_injective_iff.mpr
    have hEq : (A.submatrix _root_.id (η ∘ Sum.inl)).col=v := by
      funext i q
      change A q (η (.inl i))=v i q
      rw [hη]
      exact congrFun (hj i) q
    rw [hEq]
    exact hi
  have hSeed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix
        _root_.id (η ∘ Sum.inl)).mulVec := by
    refine ⟨literalMarkPack294 m,?_⟩
    rw [eval_literalJac294,literalMarkOf_pack294]
    exact hCols
  obtain ⟨q,hq,hqOpen⟩ := fan_raw_word_den_open307 η hSeed
  obtain ⟨x,hx⟩ := (show RectangularH3.Contact.Generic
    (fun x => eval x (fanRawPolyDen307 (r:=r) η)≠0) from ⟨q,hq,hqOpen⟩).nonempty
  exact ⟨d,J,inferInstance,η,fun h => hx (by rw [h,map_zero]),
    fun u => by rw [eval_literalJac294]; exact hMax (literalMarkOf294 u),hSeed⟩

#print axioms actual_defect_gram_pivot_scratch
end
end RectangularH3.FortyEight.SmallWide
