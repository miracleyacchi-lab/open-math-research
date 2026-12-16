import FourCauchy

/-! The rectangular list of normal coefficients has a selected square
block. Check that block at the unlinked limit, then move to a common
actual configuration where all reciprocal chart coordinates exist. -/
namespace RectangularH3.Four
open MvPolynomial
noncomputable section

def rCoef {K : Type*} [Semiring K] (src : Fin 4) (u : K)
    (l : Fin 2) (z : Fin 4) : K :=
  (if target src l = z then 1 else 0) +
    if 2 ≤ src.val ∧ l = 0 ∧ backup src = z then u else 0

theorem rCoef_zero {K : Type*} [Semiring K] (src : Fin 4) (l : Fin 2) (z : Fin 4) :
    rCoef (K := K) src 0 l z = if target src l = z then 1 else 0 := by simp [rCoef]

theorem map_rCoef {K L : Type*} [Semiring K] [Semiring L] (f : K →+* L)
    (src : Fin 4) (u : K) (l : Fin 2) (z : Fin 4) :
    f (rCoef src u l z) = rCoef src (f u) l z := by
  unfold rCoef
  split_ifs <;> simp

namespace GroupSizes
variable {x y b : ℕ} (D : GroupSizes x y b)

def weight (w : Fin 4 → ℂ) (i j : D.Cols) : ℂ :=
  (w j.1-w i.1)*(D.node i-D.node j)⁻¹

abbrev Vars := Fin 4 ⊕ D.Cols

def basisM : Matrix D.Checked (Slots x y) (MvPolynomial D.Vars ℂ) :=
  fun a p =>
    let c := rCoef p.1.1 (X (.inr (D.selected p.1))) p.2 a.1
    a.2.elim c (fun j => c * (X (.inl a.1)-X (.inl p.1.1)) *
      C ((D.node (D.selected p.1)-D.node ⟨a.1,j⟩)⁻¹))

def selectedM : Matrix D.Checked D.Checked (MvPolynomial D.Vars ℂ) :=
  (D.basisM).submatrix id D.chosen

theorem basis_eval (w : Fin 4 → ℂ) (u : D.Cols → ℂ) (a : D.Checked) (p : Slots x y) :
    eval (Sum.elim w u) (D.basisM a p) =
      let c := rCoef p.1.1 (u (D.selected p.1)) p.2 a.1
      a.2.elim c (fun j => c * D.weight w (D.selected p.1) ⟨a.1,j⟩) := by
  rcases a with ⟨z,i|i⟩
  · simp only [basisM,Option.elim_none,map_rCoef,eval_X,Sum.elim_inr]
  · simp only [basisM,Option.elim_some,map_mul,map_sub,map_rCoef,eval_X,eval_C,
      Sum.elim_inl,Sum.elim_inr,weight,mul_assoc]
    rfl

theorem selected_zero (w : Fin 4 → ℂ) (z zz : Fin 4) (r : D.Tests z) (i : D.Tests zz) :
    eval (Sum.elim w (fun _ : D.Cols => 0)) (D.selectedM ⟨z,r⟩ ⟨zz,i⟩) =
      if h : zz=z then eval w (D.localM z r (h ▸ i)) else 0 := by
  classical
  change eval _ (D.basisM ⟨z,r⟩ (D.chosen ⟨zz,i⟩)) = _
  have hp : D.chosen ⟨zz,i⟩ = (D.picks zz i).val := rfl
  rw [hp,basis_eval,rCoef_zero]
  have he : slotTarget (D.chosen ⟨zz,i⟩) = zz := (D.picks zz i).property
  change target (D.picks zz i).val.1.1 (D.picks zz i).val.2 = zz at he
  change (_ : ℂ) = _
  by_cases hh : zz = z
  · subst zz
    cases r <;> simp [he,localM,source,weight]
  · cases r <;> simp [he,hh]

theorem selected_zero_action (w : Fin 4 → ℂ) (u : D.Checked → ℂ)
    (z : Fin 4) (r : D.Tests z) :
    ((D.selectedM).map (eval (Sum.elim w (fun _ : D.Cols => 0)))).mulVec u ⟨z,r⟩ =
      ((D.localM z).map (eval w)).mulVec (fun i => u ⟨z,i⟩) r := by
  change (∑ a : D.Checked, eval _ (D.selectedM ⟨z,r⟩ a)*u a) = _
  rw [Fintype.sum_sigma,Finset.sum_eq_single z]
  · simp [selected_zero,Matrix.mulVec,dotProduct]
  · intro k _ hk
    simp [selected_zero,hk]
  · simp

theorem selected_generic :
    Contact.Generic (fun g : D.Vars → ℂ => Function.Injective ((D.selectedM).map (eval g)).mulVec) := by
  apply Contact.generic_injective
  obtain ⟨w,hw⟩ := D.common_local
  refine ⟨Sum.elim w (fun _ => 0),?_⟩
  intro p q h
  funext ⟨z,i⟩
  have ht (r : D.Tests z) := congrFun h ⟨z,r⟩
  simp only [selected_zero_action] at ht
  exact congrFun (hw z (funext ht)) i

theorem chart_generic (j : D.Cols) :
    Contact.Generic (fun g : D.Vars → ℂ => g (.inr j) ≠ 0) := by
  refine ⟨X (.inr j),X_ne_zero _,?_⟩
  intro w hw
  simpa only [eval_X] using hw

theorem chosen_exists : ∃ g : D.Vars → ℂ, (∀ j : D.Cols, g (.inr j) ≠ 0) ∧
    Function.Injective ((D.selectedM).map (eval g)).mulVec := by
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  exact ((Contact.generic_forall D.chart_generic).and D.selected_generic).nonempty

#print axioms chosen_exists
end GroupSizes
end
end RectangularH3.Four
