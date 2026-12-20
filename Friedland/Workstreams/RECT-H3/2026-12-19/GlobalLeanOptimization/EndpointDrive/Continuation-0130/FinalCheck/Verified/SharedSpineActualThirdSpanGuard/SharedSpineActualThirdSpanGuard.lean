import SharedSpineActualOutsideVandermonde
import Mathlib.RingTheory.MvPolynomial.Basic

namespace RectangularH3.SharedSpine.Literal
open Matrix Module MvPolynomial

/-- Determinant on the independent raw third-coordinate variables after
deleting mark i. Vandermonde is used only to prove this guard nonzero;
the final maximal point is not assumed to be Vandermonde. -/
noncomputable def actual_third_span_guard
    {Z : Type*} {r c : ℕ} (hcr : c≤r) (i : Fin (r+1))
    (idx : (Fin (r+1) × Fin c) ↪ Z) : MvPolynomial Z ℂ :=
  Matrix.det (Matrix.of (fun j k : Fin c => MvPolynomial.X
    (idx (i.succAbove (Fin.castLE hcr j), k))))

theorem actual_third_span_guard_nonzero
    {Z : Type*} {r c : ℕ} (hcr : c≤r) (i : Fin (r+1))
    (idx : (Fin (r+1) × Fin c) ↪ Z) :
    actual_third_span_guard hcr i idx ≠ 0 := by
  classical
  let v : Fin (r+1) × Fin c → ℂ := fun p => (p.1.val : ℂ)^p.2.val
  let x : Z → ℂ := Function.extend idx v (fun _ => 0)
  have hx (b : Fin (r+1) × Fin c) : x (idx b) = v b :=
    Function.Injective.extend_apply idx.injective _ _ _
  let B := Matrix.vandermonde (fun j : Fin c => ((i.succAbove (Fin.castLE hcr j)).val : ℂ))
  have hBi : Function.Injective (fun j : Fin c =>
      ((i.succAbove (Fin.castLE hcr j)).val : ℂ)) :=
    Nat.cast_injective.comp (Fin.val_injective.comp
      (Fin.succAbove_right_injective.comp (Fin.castLE_injective hcr)))
  have hread : eval x (actual_third_span_guard hcr i idx) = B.det := by
    unfold actual_third_span_guard
    rw [(eval x).map_det]
    congr 1
    ext j k
    simp [B, v, hx, Matrix.vandermonde_apply]
  exact fun h => (Matrix.det_vandermonde_ne_zero_iff.mpr hBi) (by rw [← hread,h,map_zero])

theorem actual_third_rows_span_at_guard
    {Z : Type*} {r c : ℕ} (hcr : c≤r) (i : Fin (r+1))
    (idx : (Fin (r+1) × Fin c) ↪ Z)
    (v : Z → ℂ) (hv : eval v (actual_third_span_guard hcr i idx) ≠ 0) :
    Submodule.span ℂ (Set.range (fun j : {j : Fin (r+1) // j ≠ i} =>
      (fun k : Fin c => v (idx (j.val,k))))) = ⊤ := by
  classical
  let B : Matrix (Fin c) (Fin c) ℂ :=
    fun j k => v (idx (i.succAbove (Fin.castLE hcr j),k))
  have hread : eval v (actual_third_span_guard hcr i idx) = B.det := by
    unfold actual_third_span_guard
    rw [(eval v).map_det]
    congr 1
    ext j k
    simp [B]
  have hB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr
    (isUnit_iff_ne_zero.mpr (hread ▸ hv))
  have hsp : Submodule.span ℂ (Set.range B.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row B, Matrix.rank_of_isUnit B hB, Module.finrank_pi]
  apply top_unique
  rw [← hsp]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨⟨i.succAbove (Fin.castLE hcr j),Fin.succAbove_ne _ _⟩,rfl⟩

/-- At the raw point selected by the guard, the full-rank restriction is
already witnessed by original kept labels. -/
theorem actual_outside_selected_of_third_span
    {a b c r w : ℕ} (i : Fin r) (z : Fin r → Fin c → ℂ)
    (hz : Submodule.span ℂ (Set.range (fun j : {j : Fin r // j ≠ i} => z j.val)) = ⊤)
    (_U : Submodule ℂ (Vel a b)) (D : (Fin c → ℂ) →ₗ[ℂ] (_U →ₗ[ℂ] ℂ))
    (hr : finrank ℂ (LinearMap.range D) = w) :
    ∃ j : Fin w ↪ Fin r, (∀ t, j t ≠ i) ∧
      LinearIndependent ℂ (fun t => D (z (j t))) := by
  classical
  let v := D ∘ (fun j : {j : Fin r // j ≠ i} => z j.val)
  have hsp : Submodule.span ℂ (Set.range v) = LinearMap.range D := by
    change Submodule.span ℂ (Set.range (D ∘ (fun j : {j : Fin r // j ≠ i} => z j.val))) = _
    rw [Set.range_comp, ← Submodule.map_span,hz,Submodule.map_top]
  obtain ⟨κ,s,hs,hss,hli⟩ := exists_linearIndependent' ℂ v
  let : Finite κ := Finite.of_injective s hs
  let : Fintype κ := Fintype.ofFinite κ
  have hc : Fintype.card κ = w := by
    rw [← finrank_span_eq_card hli, hss,hsp,hr]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨⟨fun t => (s (e t)).val, Subtype.val_injective.comp (hs.comp e.injective)⟩,
    fun t => (s (e t)).property, hli.comp e e.injective⟩

#print axioms actual_outside_selected_of_third_span
#print axioms actual_third_span_guard_nonzero
#print axioms actual_third_rows_span_at_guard
end RectangularH3.SharedSpine.Literal
