import SixOneCommonOwnerChart
import SixOneRawEvenWeights
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module Function MvPolynomial
noncomputable section

theorem rawOwner_realize_restriction {B I D J : Type*}
    [Fintype B] [DecidableEq B] [Fintype I] [Fintype D] [Fintype J]
    (layout : I ⊕ D ≃ B) (src : J ↪ B)
    (A : Matrix I J ℂ) (hA : Surjective A.mulVec) :
    ∃ F : Matrix B B ℂ, F.det ≠ 0 ∧
      ∀ i j, F⁻¹ (layout (Sum.inl i)) (src j) = A i j := by
  classical
  let restrict : (B → ℂ) →ₗ[ℂ] (J → ℂ) := {
    toFun := fun x => x ∘ src
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hre : Surjective restrict := by
    intro v
    exact ⟨Function.extend src v 0, funext (src.injective.extend_apply v 0)⟩
  let P := A.mulVecLin.comp restrict
  have hp : Surjective P := hA.comp hre
  have hdim := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp,finrank_top,
    Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card] at hdim
  have hcard := Fintype.card_congr layout
  rw [Fintype.card_sum] at hcard
  have hD : Fintype.card D = finrank ℂ (LinearMap.ker P) := by omega
  let Y : Basis D ℂ (LinearMap.ker P) :=
    (Module.finBasis ℂ (LinearMap.ker P)).reindex (Fintype.equivFinOfCardEq hD).symm
  obtain ⟨E,hE,_⟩ := SixOneCommonOwnerChart.ownerFrame_of_basis P hp Y
  let S : (B → ℂ) ≃ₗ[ℂ] ((I → ℂ) × (D → ℂ)) :=
    { toFun := fun x => (fun i => x (layout (Sum.inl i)), fun d => x (layout (Sum.inr d)))
      invFun := fun x b => (layout.symm b).elim x.1 x.2
      left_inv := by
        intro x
        funext b
        obtain ⟨j,rfl⟩ := layout.surjective b
        cases j <;> simp
      right_inv := by
        intro x
        apply Prod.ext <;> funext j <;> simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let H := S.trans E
  let F := H.toLinearMap.toMatrix'
  let G := H.symm.toLinearMap.toMatrix'
  have hGF : G * F = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have he : H.symm.toLinearMap.comp H.toLinearMap = LinearMap.id := by
      ext x
      simp
    rw [he,LinearMap.toMatrix'_id]
  have hdet : F.det ≠ 0 := by
    intro h
    have hv := congrArg Matrix.det hGF
    rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at hv
    exact zero_ne_one hv
  refine ⟨F,hdet,fun i j => ?_⟩
  rw [Matrix.inv_eq_left_inv hGF]
  change H.symm.toLinearMap.toMatrix' (layout (Sum.inl i)) (src j) = _
  rw [LinearMap.toMatrix'_apply]
  let x : B → ℂ := Pi.single (src j) (1:ℂ)
  have h1 (v : B → ℂ) : ((S v).1) i = v (layout (Sum.inl i)) := rfl
  have h2 : (S (H.symm x)).1 = P x := by
    have he := hE (S (H.symm x)).1 (S (H.symm x)).2
    change P (H (H.symm x)) = _ at he
    simpa using he.symm
  change H.symm x (layout (Sum.inl i)) = _
  calc
    H.symm x (layout (Sum.inl i)) = (S (H.symm x)).1 i := (h1 (H.symm x)).symm
    _ = P x i := congrFun h2 i
    _ = A i j := ?_
  have hx : restrict x = Pi.single j 1 := by
    funext j'
    change x (src j') = ((Pi.single j (1:ℂ) : J → ℂ) j')
    simp [x,Pi.single_apply,src.injective.eq_iff]
  change A.mulVec (restrict x) i = _
  rw [hx,Matrix.mulVec_single_one]
  rfl

theorem rawOwner_realize_three_restrictions
    {G B J I₁ I₂ I₃ D₁ D₂ D₃ : Type*} [DecidableEq G]
    [Fintype B] [DecidableEq B] [Fintype J]
    [Fintype I₁] [Fintype I₂] [Fintype I₃] [Fintype D₁] [Fintype D₂] [Fintype D₃]
    (src g₁ g₂ g₃ : G)
    (hs₁ : src ≠ g₁) (hs₂ : src ≠ g₂) (hs₃ : src ≠ g₃)
    (h₁₂ : g₁ ≠ g₂) (h₁₃ : g₁ ≠ g₃) (h₂₃ : g₂ ≠ g₃)
    (col : J ↪ B) (lay₁ : I₁ ⊕ D₁ ≃ B) (lay₂ : I₂ ⊕ D₂ ≃ B) (lay₃ : I₃ ⊕ D₃ ≃ B)
    (A₁ : Matrix I₁ J ℂ) (A₂ : Matrix I₂ J ℂ) (A₃ : Matrix I₃ J ℂ)
    (ha₁ : Surjective A₁.mulVec) (ha₂ : Surjective A₂.mulVec) (ha₃ : Surjective A₃.mulVec) :
    ∃ x : G × B × B → ℂ, (∀ g, eval x (rawOwnerFrame (B:=B) g).det ≠ 0) ∧
      (∀ i j, ((((rawOwnerFrame g₁).map (eval x))⁻¹ *
          (rawOwnerFrame src).map (eval x)) : Matrix B B ℂ) (lay₁ (Sum.inl i)) (col j) = A₁ i j) ∧
      (∀ i j, ((((rawOwnerFrame g₂).map (eval x))⁻¹ *
          (rawOwnerFrame src).map (eval x)) : Matrix B B ℂ) (lay₂ (Sum.inl i)) (col j) = A₂ i j) ∧
      (∀ i j, ((((rawOwnerFrame g₃).map (eval x))⁻¹ *
          (rawOwnerFrame src).map (eval x)) : Matrix B B ℂ) (lay₃ (Sum.inl i)) (col j) = A₃ i j) := by
  obtain ⟨F₁,hd₁,hF₁⟩ := rawOwner_realize_restriction lay₁ col A₁ ha₁
  obtain ⟨F₂,hd₂,hF₂⟩ := rawOwner_realize_restriction lay₂ col A₂ ha₂
  obtain ⟨F₃,hd₃,hF₃⟩ := rawOwner_realize_restriction lay₃ col A₃ ha₃
  let F (g : G) : Matrix B B ℂ := if g=g₁ then F₁ else if g=g₂ then F₂ else if g=g₃ then F₃ else 1
  let x (p : G × B × B) := F p.1 p.2.1 p.2.2
  have hx (g : G) : (rawOwnerFrame g).map (eval x) = F g := by
    ext i j
    simp [rawOwnerFrame,x]
  have hf₁ : F g₁ = F₁ := by simp [F]
  have hf₂ : F g₂ = F₂ := by simp [F,Ne.symm h₁₂]
  have hf₃ : F g₃ = F₃ := by simp [F,Ne.symm h₁₃,Ne.symm h₂₃]
  have hfs : F src = 1 := by simp [F,hs₁,hs₂,hs₃]
  refine ⟨x,?_,?_,?_,?_⟩
  · intro g
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hx]
    by_cases hg₁ : g=g₁
    · rw [hg₁,hf₁]; exact hd₁
    by_cases hg₂ : g=g₂
    · rw [hg₂,hf₂]; exact hd₂
    by_cases hg₃ : g=g₃
    · rw [hg₃,hf₃]; exact hd₃
    simp [F,hg₁,hg₂,hg₃]
  · intro i j
    rw [hx,hx,hf₁,hfs,mul_one]
    exact hF₁ i j
  · intro i j
    rw [hx,hx,hf₂,hfs,mul_one]
    exact hF₂ i j
  · intro i j
    rw [hx,hx,hf₃,hfs,mul_one]
    exact hF₃ i j
end
end RectangularH3.FirstAxes.SixOne
