import SecondMovingKernel92
import PaperPivotPartition85

/-! Specify a compatible jet in original coordinates, not in an input
pivot/complement encoding. Then solve the actual polynomial row equations. -/
namespace RectangularH3.Paper
open Polynomial Matrix
open scoped Polynomial Matrix BigOperators
variable {K P E : Type} [Field K] [Fintype P] [Fintype E] [DecidableEq P]

@[instance_reducible] noncomputable def pivotFintype93 (pivot : P ↪ E) : Fintype (pivotRest85 pivot) := by
  classical
  exact (inferInstance : Fintype {j : E // j ∉ Set.range pivot})

theorem moving_original_rows93 (W : Matrix P E K[X])
    (pivot : P ↪ E) (hA : ((jet0Mat83 W).submatrix id pivot).det ≠ 0)
    (c₀ c₁ : E → K) (h0 : ∀ i, ∑ j, (W i j).eval 0 * c₀ j = 0)
    (h1 : ∀ i, ∑ j, ((W i j).derivative.eval 0 * c₀ j +
      (W i j).eval 0 * c₁ j) = 0) :
    ∃ s : E → K[X],
      (∀ t i, ∑ j, (W i j).eval t * (s j).eval t = 0) ∧
      (∀ j, (s j).eval 0 = c₀ j) ∧
      (∀ j, (s j).derivative.eval 0 = c₁ j) := by
  classical
  let F := pivotRest85 pivot
  let _ : Fintype F := pivotFintype93 pivot
  let e : P ⊕ F ≃ E := pivotPartition85 pivot
  let A : Matrix P P K[X] := W.submatrix id (e ∘ Sum.inl)
  let B : Matrix P F K[X] := W.submatrix id (e ∘ Sum.inr)
  let mkP (c : E → K) : Matrix P Unit K := fun j _ => c (e (.inl j))
  let mkF (c : E → K) : Matrix F Unit K := fun j _ => c (e (.inr j))
  have ha : (jet0Mat83 A).det ≠ 0 := by
    have hM : jet0Mat83 A = (jet0Mat83 W).submatrix id pivot := by
      ext i j
      change (W i (e (.inl j))).eval 0 = (W i (pivot j)).eval 0
      rw [pivotPartition_left85]
    rwa [hM]
  have hz : jet0Mat83 A * mkP c₀ + jet0Mat83 B * mkF c₀ = 0 := by
    ext i j
    have h := h0 i
    rw [← e.sum_comp] at h
    change ((∑ k : P, (W i (e (.inl k))).eval 0 * c₀ (e (.inl k))) +
      ∑ k : F, (W i (e (.inr k))).eval 0 * c₀ (e (.inr k))) = 0
    simpa only [Fintype.sum_sum_type,Function.comp_apply] using h
  have hd : jet1Mat83 A * mkP c₀ + jet0Mat83 A * mkP c₁ +
      (jet1Mat83 B * mkF c₀ + jet0Mat83 B * mkF c₁) = 0 := by
    ext i j
    have h := h1 i
    rw [← e.sum_comp] at h
    simp only [Fintype.sum_sum_type,Finset.sum_add_distrib] at h
    change ((∑ k : P, (W i (e (.inl k))).derivative.eval 0 * c₀ (e (.inl k))) +
        (∑ k : P, (W i (e (.inl k))).eval 0 * c₁ (e (.inl k)))) +
      ((∑ k : F, (W i (e (.inr k))).derivative.eval 0 * c₀ (e (.inr k))) +
        ∑ k : F, (W i (e (.inr k))).eval 0 * c₁ (e (.inr k))) = 0
    calc
      _ = _ := by abel
      _ = 0 := h
  obtain ⟨s,hs,hs0,hs1⟩ := moving_covector92 A B e ha (mkP c₀) (mkP c₁)
    (mkF c₀) (mkF c₁) hz hd
  have eq (c : E → K) (j : E) :
      Sum.elim (fun k => mkP c k ()) (fun k => mkF c k ()) (e.symm j) = c j := by
    calc
      _ = c (e (e.symm j)) := by cases e.symm j <;> rfl
      _ = _ := congrArg c (e.apply_symm_apply j)
  refine ⟨s,?_,fun j => (hs0 j).trans (eq _ j),fun j => (hs1 j).trans (eq _ j)⟩
  intro t i
  have h := congrFun (hs t) i
  have he (j : E) : Sum.elim (fun k => A i k) (fun k => B i k) (e.symm j) = W i j := by
    calc
      _ = W i (e (e.symm j)) := by cases e.symm j <;> rfl
      _ = _ := congrArg (W i) (e.apply_symm_apply j)
  simpa only [Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,coe_evalRingHom,he,Pi.zero_apply] using h

#print axioms moving_original_rows93
end RectangularH3.Paper
