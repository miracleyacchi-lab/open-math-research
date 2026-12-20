import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace RectangularH3.SharedSpine
open Module
/-- FULL_MULTIBATCH §1: choose the actual scalar label reserves simultaneously.
Only the lower bound k on each batch annihilator's dimension is needed. -/
theorem scalar_reserve_independent
    {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (k : ℕ) (W : Fin k → Submodule K V) (hW : ∀ i, k ≤ finrank K (W i)) :
    ∃ v : Fin k → V, LinearIndependent K v ∧ ∀ i, v i ∈ W i := by
  induction k with
  | zero =>
    let v : Fin 0 → V := Fin.elim0
    exact ⟨v, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
  | succ k ih =>
    let W₀ : Fin k → Submodule K V := fun i => W i.castSucc
    obtain ⟨v,hv,hmem⟩ := ih W₀ (fun i => Nat.le_trans (Nat.le_succ _) (hW i.castSucc))
    let S := Submodule.span K (Set.range v)
    have hs : finrank K S = k := by simpa [S] using finrank_span_eq_card hv
    have hx : ∃ z, z ∈ W (Fin.last k) ∧ z ∉ S := by
      by_contra! hn
      have hle : W (Fin.last k) ≤ S := fun z hz => hn z hz
      have hdim := Submodule.finrank_mono hle
      have hbig := hW (Fin.last k)
      omega
    obtain ⟨z,hz,hzs⟩ := hx
    refine ⟨Fin.snoc v z, ?_, ?_⟩
    · exact linearIndependent_finSnoc.mpr ⟨hv,hzs⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hz
      · simpa [W₀] using hmem j
#print axioms scalar_reserve_independent
/-- Joint kernel for each batch has the exact count used in FULL_MULTIBATCH,
regardless of whether that target tuple is already in general position. -/
theorem prescribed_normal_scalar_reserves
    {K V B : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [DecidableEq B]
    (k f : ℕ) (batch : Fin k → B) (r : Fin k → Fin f → Dual K V)
    (h : ∀ j, k + Fintype.card {i : Fin k // batch i = batch j} * f ≤ finrank K V) :
    ∃ v : Fin k → V, LinearIndependent K v ∧
      ∀ i j, batch i = batch j → ∀ l, r i l (v j) = 0 := by
  let T := fun j : Fin k => {i : Fin k // batch i = batch j} × Fin f
  let F : (j : Fin k) → V →ₗ[K] (T j → K) :=
    fun j => LinearMap.pi (fun i => r i.1.val i.2)
  have hW (j : Fin k) : k ≤ finrank K (LinearMap.ker (F j)) := by
    have hle := Submodule.finrank_le (LinearMap.range (F j))
    rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin] at hle
    have hh := LinearMap.finrank_range_add_finrank_ker (F j)
    have hj := h j
    omega
  obtain ⟨v,hv,hvW⟩ := scalar_reserve_independent k (fun j => LinearMap.ker (F j)) hW
  refine ⟨v,hv,?_⟩
  intro i j hij l
  exact congrFun (LinearMap.mem_ker.mp (hvW j)) (⟨i,hij⟩,l)
#print axioms prescribed_normal_scalar_reserves
/-- Coordinates of the scalar-fibre decomposition through a single invertible
frame. Every prescribed normal has zero coefficients on its own reserves. -/
theorem prescribed_normal_scalar_chart
    {K V B : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [DecidableEq B]
    (k f : ℕ) (batch : Fin k → B) (r : Fin k → Fin f → Dual K V)
    (h : ∀ j, k + Fintype.card {i : Fin k // batch i = batch j} * f ≤ finrank K V) :
    ∃ (Y₀ : Submodule K V) (M : (Y₀ × (Fin k → K)) ≃ₗ[K] V),
      ∀ i j, batch i = batch j → ∀ l, r i l (M (0, Pi.single j 1)) = 0 := by
  classical
  obtain ⟨v,hv,hzero⟩ := prescribed_normal_scalar_reserves k f batch r h
  let S := Submodule.span K (Set.range v)
  let b : Basis (Fin k) K S := Basis.span hv
  obtain ⟨Y₀,hcompl⟩ := S.exists_isCompl
  let M : (Y₀ × (Fin k → K)) ≃ₗ[K] V :=
    ((LinearEquiv.refl K Y₀).prodCongr b.equivFun.symm).trans
      (Submodule.prodEquivOfIsCompl Y₀ S hcompl.symm)
  have hM (j : Fin k) : M (0, Pi.single j 1) = v j := by
    have hb : b.equivFun (b j) = Pi.single j 1 := by
      rw [Basis.equivFun_apply, Basis.repr_self, Finsupp.single_eq_pi_single]
    change Y₀.prodEquivOfIsCompl S hcompl.symm (0,b.equivFun.symm (Pi.single j 1)) = _
    rw [← hb,LinearEquiv.symm_apply_apply,Submodule.coe_prodEquivOfIsCompl']
    change (0 : V) + (b j).val = _
    rw [zero_add]
    exact Basis.coe_span_apply hv j
  exact ⟨Y₀,M,fun i j hij l => by rw [hM]; exact hzero i j hij l⟩
#print axioms prescribed_normal_scalar_chart
end RectangularH3.SharedSpine



namespace RectangularH3.SharedSpine
open Module LinearMap
/-- The actual affine incidence chart reaches every full normal-frame tuple:
at the target-covering witness the d-frame can be padded with zero columns.
Full rank and the fixed-P admissibility guards are imposed only afterwards
on the common affine source. -/
theorem prescribed_full_normal_affine_chart
    {K Y D B : Type} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup D] [Module K D] [DecidableEq B]
    (k f d : ℕ) (hfd : f ≤ d) (batch : Fin k → B)
    (A : Fin k → Fin f → Dual K (Y × D))
    (h : ∀ j, k + Fintype.card {i : Fin k // batch i = batch j} * f ≤ finrank K Y) :
    ∃ (Y₀ : Submodule K Y) (M : (Y₀ × (Fin k → K)) ≃ₗ[K] Y)
      (H : Fin k → Fin d → Dual K (Y₀ × D))
      (lift : Fin k → Fin f → Fin k → K),
      (∀ i j, batch i = batch j → ∀ l, lift i l j = 0) ∧
      ∀ (i : Fin k) (l : Fin f) (z : Y₀) (a : Fin k → K) (w : D),
        A i l (M (z,a),w) = H i (Fin.castLE hfd l) (z,w) + ∑ j, a j * lift i l j := by
  classical
  let r : Fin k → Fin f → Dual K Y := fun i l => (A i l).comp (inl K Y D)
  obtain ⟨Y₀,M,hM⟩ := prescribed_normal_scalar_chart k f batch r h
  let core₀ : (Y₀ × D) →ₗ[K] (Y₀ × (Fin k → K)) :=
    (fst K Y₀ D).prod 0
  let core : (Y₀ × D) →ₗ[K] (Y × D) :=
    (M.toLinearMap.comp core₀).prod (snd K Y₀ D)
  let H : Fin k → Fin d → Dual K (Y₀ × D) :=
    fun i t => if ht : t.val < f then (A i ⟨t.val,ht⟩).comp core else 0
  let lift : Fin k → Fin f → Fin k → K :=
    fun i l j => A i l (M (0,Pi.single j 1),0)
  refine ⟨Y₀,M,H,lift, ?_,?_⟩
  · intro i j hij l
    exact hM i j hij l
  · intro i l z a w
    have hH : H i (Fin.castLE hfd l) (z,w) = A i l (M (z,0),w) := by
      simp [H,core,core₀]
    rw [hH]
    have hsplit : (M (z,a),w) = (M (z,0),w) + (M (0,a),0) := by
      rw [Prod.mk_add_mk,add_zero, ← map_add]
      simp
    rw [hsplit,map_add]
    congr 1
    let s := (M.toLinearMap.comp (inr K Y₀ (Fin k → K)))
    let t := (A i l).comp ((inl K Y D).comp s)
    change t a = _
    have ha : (∑ j, a j • (Pi.single j 1 : Fin k → K)) = a := by
      simpa [Pi.basisFun_apply] using (Pi.basisFun K (Fin k)).sum_repr a
    conv_lhs => rw [← ha]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    rfl
#print axioms prescribed_full_normal_affine_chart
end RectangularH3.SharedSpine
