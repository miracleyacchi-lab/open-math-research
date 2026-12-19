import CoreFanGenericRadial313

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial Module LinearMap RectangularH3.Contact
open scoped BigOperators
noncomputable section
variable {a b c r : ℕ}

theorem fan_radial_intersection_open314 (p : Fin a) (q : Fin b)
    (i : Fin r) (e : {j : Fin r // j ≠ i} ↪ OffCell313 p q) :
    Generic (fun x : Arm293 a b c r → ℂ =>
      Submodule.span ℂ (Set.range (literalRadial302 x)) ⊓
        range ((pairPoly300 i).map (eval x)).mulVecLin = ℂ ∙ literalRadial302 x i) := by
  classical
  let M := (radialTest313 (c:=c) i p q).submatrix e _root_.id
  obtain ⟨z,hz⟩ := radial_test_seed313 (c:=c) i p q e
  have hz' : Function.Surjective (M.map (eval z)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz))
  refine (generic_surjective M ⟨z,hz'⟩).mono ?_
  intro x hx
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    (Matrix.mulVec_surjective_iff_isUnit.mp hx)
  have hown : literalRadial302 x i ∈ range ((pairPoly300 i).map (eval x)).mulVecLin := by
    refine ⟨Sum.elim (fun _ => 0) ((literalMarkOf294 x).y i),?_⟩
    funext z
    change (((pairPoly300 i).map (eval x)).mulVec _) z = _
    rw [pair_tangent_eval300]
    simp [literalRadial302]
  apply le_antisymm
  · rintro v ⟨hv, u, hu⟩
    obtain ⟨coef, hcoef⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
    have hnull : ((M.map (eval x)).mulVec) (fun j => coef j.val) = 0 := by
      have hzero : pairTest313 i p q x v = 0 := by
        rw [← hu]
        exact pair_test_tangent313 i p q x u
      rw [← hcoef,map_sum] at hzero
      funext z
      have H := congrFun hzero (e z)
      simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at H
      rw [← Fintype.sum_subtype_add_sum_subtype (p := fun j : Fin r => j ≠ i)
        (f := fun j => coef j * pairTest313 i p q x (literalRadial302 x j) (e z))] at H
      have hs : (∑ j : {j : Fin r // ¬ j ≠ i},
          coef j.val * pairTest313 i p q x (literalRadial302 x j.val) (e z)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hj : j.val = i := not_ne_iff.mp j.property
        rw [hj,pair_test_radial313]
        ring
      rw [hs,add_zero] at H
      change (∑ j, (M.map (eval x)) z j * coef j.val) = 0
      convert H using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [pair_test_radial313]
      simp only [M, Matrix.map_apply,Matrix.submatrix_apply,id_eq,radialTest313,
        Matrix.of_apply,map_mul,map_sub,eval_X,literalMarkOf294]
      ring
    have hcoef0 : (fun j : {j : Fin r // j ≠ i} => coef j.val) = 0 :=
      inj (hnull.trans (Matrix.mulVec_zero _).symm)
    rw [← hcoef,Finset.sum_eq_single i]
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · intro j _ hj
      have h : coef j = 0 := congrFun hcoef0 ⟨j,hj⟩
      rw [h,zero_smul]
    · simp
  · apply Submodule.span_le.mpr
    rintro v (rfl : v = literalRadial302 x i)
    exact ⟨Submodule.subset_span ⟨i,rfl⟩,hown⟩

private theorem card_except314 {N : ℕ} (i : Fin N) :
    Fintype.card {j : Fin N // j ≠ i} = N-1 := by
  let z : {j : Fin N // j = i} ≃ Unit :=
    ⟨fun _ => (), fun _ => ⟨i,rfl⟩, fun x => Subtype.ext x.property.symm, fun _ => rfl⟩
  rw [Fintype.card_subtype_compl (fun j : Fin N => j = i),
    Fintype.card_congr z,Fintype.card_unit,Fintype.card_fin]

theorem fan_all_radial_intersections_open314 (ha : 0 < a) (hb : 0 < b)
    (hsize : r-1 ≤ (a-1)*(b-1)) {σ : Type*} (mark : Arm293 a b c r ↪ σ) :
    Generic (fun x : σ → ℂ => ∀ i : Fin r,
      Submodule.span ℂ (Set.range (literalRadial302 (x ∘ mark))) ⊓
        range ((pairPoly300 i).map (eval (x ∘ mark))).mulVecLin =
          ℂ ∙ literalRadial302 (x ∘ mark) i) := by
  classical
  let p : Fin a := ⟨0,ha⟩
  let q : Fin b := ⟨0,hb⟩
  apply generic_forall
  intro i
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α:={j : Fin r // j ≠ i}) (β:=OffCell313 p q) (by
      unfold OffCell313
      rw [Fintype.card_prod,card_except314,card_except314,card_except314]
      exact hsize)
  obtain ⟨P,hP,hOpen⟩ := fan_radial_intersection_open314 (c:=c) p q i e
  refine ⟨rename mark P,fun hv => hP ((rename_injective _ mark.injective) (by simpa using hv)),?_⟩
  intro x hx
  exact hOpen _ (by simpa only [eval_rename] using hx)

theorem fan_radial_intersection_budget314 (ha : 0 < a) (hb : 0 < b)
    (hsize : r-1 ≤ (a-1)*(b-1)) {σ : Type*} (mark : Arm293 a b c r ↪ σ) :
    Generic (fun x : σ → ℂ => ∀ i : Fin r,
      finrank ℂ ↥(Submodule.span ℂ (Set.range (literalRadial302 (x ∘ mark))) ⊓
        range ((pairPoly300 i).map (eval (x ∘ mark))).mulVecLin) ≤ 1) := by
  classical
  refine (fan_all_radial_intersections_open314 ha hb hsize mark).mono ?_
  intro x hx i
  rw [hx i]
  by_cases h : literalRadial302 (x ∘ mark) i = 0
  · rw [h,Submodule.span_zero_singleton,finrank_bot]
    omega
  · rw [finrank_span_singleton h]

#print axioms fan_radial_intersection_budget314
#print axioms fan_all_radial_intersections_open314
#print axioms fan_radial_intersection_open314
end
end RectangularH3.FortyEight.SmallWide
