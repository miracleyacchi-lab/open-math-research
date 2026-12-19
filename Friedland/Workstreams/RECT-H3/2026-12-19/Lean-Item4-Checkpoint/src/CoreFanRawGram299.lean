import CoreFanGram298
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
noncomputable section

def fanRawRowPerm299 {a b c r : ℕ} (π : Equiv.Perm (Fin r)) :
    Equiv.Perm (Arm293 a b c r) := Equiv.prodCongr π (Equiv.refl _)

theorem fan_raw_poly_relabel299 {a b c r : ℕ} (π : Equiv.Perm (Fin r))
    (u : Arm293 a b c r → ℂ) :
    (literalJacPoly294 a b c r).map (eval (u ∘ fanRawRowPerm299 π)) =
      ((literalJacPoly294 a b c r).map (eval u)).submatrix
        (fanRawRowPerm299 π) id := by
  ext ⟨t,p⟩ q
  rcases p with p | (p | p) <;>
    simp only [Matrix.map_apply, Matrix.submatrix_apply, literalJacPoly294, Matrix.of_apply,
      fanRawRowPerm299, Equiv.prodCongr_apply, id_eq] <;> split_ifs <;> simp_all

variable {a b c r : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

omit [Fintype J] in
def fanRawGram299 (e : I ⊕ J ≃ Fiber293 a b c) (u : Arm293 a b c r → ℂ) :
    Matrix I J ℂ :=
  let H := (literalJacPoly294 a b c r).map (eval u)
  fanGramPivot298 (H.submatrix id (e ∘ Sum.inl)) (H.submatrix id (e ∘ Sum.inr))

omit [Fintype J] in
set_option maxHeartbeats 1200000 in
theorem fan_raw_gram_relabel299 (e : I ⊕ J ≃ Fiber293 a b c)
    (π : Equiv.Perm (Fin r)) (u : Arm293 a b c r → ℂ) :
    fanRawGram299 e (u ∘ fanRawRowPerm299 π) = fanRawGram299 e u := by
  unfold fanRawGram299
  rw [fan_raw_poly_relabel299]
  let H := (literalJacPoly294 a b c r).map (eval u)
  simpa only [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp] using
    (fan_gram_pivot_relabel298 (fanRawRowPerm299 π)
      (H.submatrix id (e ∘ Sum.inl)) (H.submatrix id (e ∘ Sum.inr)))

omit [Fintype J] in
theorem fan_raw_gram_open299 (e : I ⊕ J ≃ Fiber293 a b c)
    (seed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix
        id (e ∘ Sum.inl)).mulVec) :
    Generic (fun u : Arm293 a b c r → ℂ =>
      let B := ((literalJacPoly294 a b c r).map (eval u)).submatrix id (e ∘ Sum.inl)
      IsUnit (Bᵀ * B).det) := by
  let B := (literalJacPoly294 a b c r).submatrix id (e ∘ Sum.inl)
  apply fan_gram_poly_open298 B _ seed
  intro u
  refine ⟨(fanLiteralJacReal298 u).submatrix id (e ∘ Sum.inl), ?_⟩
  exact congrArg (fun H : Matrix (Arm293 a b c r) (Fiber293 a b c) ℂ =>
    H.submatrix id (e ∘ Sum.inl)) (fan_literal_poly_real298 u)

theorem fan_raw_gram_kernel299 (e : I ⊕ J ≃ Fiber293 a b c)
    (u : Arm293 a b c r → ℂ)
    (hRank : ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hGram : let B := ((literalJacPoly294 a b c r).map (eval u)).submatrix id (e ∘ Sum.inl)
      IsUnit (Bᵀ * B).det)
    (v : I → ℂ) (w : J → ℂ) :
    (((literalJacPoly294 a b c r).map (eval u)).submatrix id e) *ᵥ Sum.elim v w = 0 ↔
      v = fanRawGram299 e u *ᵥ w := by
  let H := (literalJacPoly294 a b c r).map (eval u)
  let D := H.submatrix id e
  let B := H.submatrix id (e ∘ Sum.inl)
  let C := H.submatrix id (e ∘ Sum.inr)
  have hD : D.rank ≤ Fintype.card I := by
    rw [show D = H.submatrix (Equiv.refl _) e from rfl, Matrix.rank_submatrix]
    exact hRank
  have hsplit : Matrix.fromCols B C = D := by
    ext x y
    cases y <;> rfl
  change D *ᵥ Sum.elim v w = 0 ↔ v = fanGramPivot298 B C *ᵥ w
  rw [← hsplit, Matrix.fromCols_mulVec_sumElim]
  exact fan_gram_pivot_solves298 B C hGram (fan_gram_split_factor298 D hD hGram) v w

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem fan_raw_slice_max_open299 {σ L M : Type*} [Fintype L] [Fintype M]
    (N : Matrix L M (MvPolynomial σ ℂ)) (P : (σ → ℂ) → Prop)
    (hP : Generic P) :
    ∃ d, (∀ x, P x → (N.map (eval x)).rank ≤ d) ∧
      Generic (fun x => P x ∧ (N.map (eval x)).rank = d) := by
  classical
  let A := fun n => ∃ x : σ → ℂ, P x ∧ (N.map (eval x)).rank = n
  let d := Nat.findGreatest A (Fintype.card M)
  obtain ⟨x,hx⟩ := hP.nonempty
  obtain ⟨y,hy,hr⟩ := Nat.findGreatest_spec (P := A)
    (Matrix.rank_le_card_width (N.map (eval x))) ⟨x,hx,rfl⟩
  have hmax (u : σ → ℂ) (hu : P u) : (N.map (eval u)).rank ≤ d :=
    Nat.le_findGreatest (P := A) (Matrix.rank_le_card_width _) ⟨u,hu,rfl⟩
  refine ⟨d,hmax, (hP.and (fan_generic_poly_rank294 N y)).mono ?_⟩
  intro u hu
  exact ⟨hu.1,(hmax u hu.1).antisymm (hr.symm.le.trans hu.2)⟩

#print axioms fan_raw_slice_max_open299
#print axioms fan_raw_gram_kernel299
#print axioms fan_raw_gram_relabel299
#print axioms fan_raw_gram_open299
end
end RectangularH3.FortyEight.SmallWide
