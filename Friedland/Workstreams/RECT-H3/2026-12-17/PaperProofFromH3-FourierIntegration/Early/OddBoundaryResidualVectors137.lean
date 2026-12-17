import OddBoundaryFiveColumns137
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fin.Rev

/-! Existence, uniqueness and spanning of the 2D residual evaluation lines.
This verifies the finite-dimensional local equation system for every width,
not merely its ranks for sampled formats. -/
namespace RectangularH3.OddBoundary137

private def geom (N : ℕ) (lam z : ℂ) (j : ℕ) : ℂ := (-lam)^(N-j)*z

private theorem geom_rec {N j : ℕ} {lam z : ℂ} (hj : j<N) :
    geom N lam z j + lam*geom N lam z (j+1) = 0 := by
  unfold geom
  rw [show N-j=(N-(j+1))+1 by omega, pow_succ]
  ring

/-- The normalized rows are actual solutions of the prescribed tests. -/
noncomputable def normalizedRows (k : ℕ) (lam z : ℂ) : FiveRows :=
  let q := geom (2*k) lam z
  ⟨q,
    fun j => if j%2=0 then -eps (j/2)*q j else 0,
    fun j => if j%2=0 then -eps (j/2)*lam*q j else 0,
    fun j => if j%2=0 then 0 else (1+lam)*q j/2,
    fun j => if j%2=0 then 0 else 3*(lam-1)*q j/2⟩

private theorem normalized_even (k : ℕ) (lam z : ℂ) (i : ℕ) :
    EvenSite lam (normalizedRows k lam z) i := by
  unfold EvenSite
  have h₀ : 2*i%2=0 := by omega
  have h₁ : 2*i/2=i := by omega
  simp only [normalizedRows,h₀,h₁,if_true, add_zero, sub_zero, and_true]
  refine ⟨?_,?_⟩
  · calc
      _ = (1-eps i*eps i)*geom (2*k) lam z (2*i) := by ring
      _ = 0 := by rw [eps_mul_self]; ring
  · calc
      _ = (1-eps i*eps i)*lam*geom (2*k) lam z (2*i) := by ring
      _ = 0 := by rw [eps_mul_self]; ring

private theorem normalized_odd (k : ℕ) (lam z : ℂ) (i : ℕ) :
    OddSite lam (normalizedRows k lam z) i := by
  unfold OddSite
  have h₀ : (2*i+1)%2 ≠ 0 := by omega
  simp only [normalizedRows,h₀,if_false, true_and]
  constructor <;> ring

private theorem normalized_chord (k : ℕ) (lam z : ℂ) {i : ℕ} (hi : i<k) :
    Chord lam (normalizedRows k lam z) i := by
  apply (chord_iff_recurrence (normalized_even k lam z i) (normalized_odd k lam z i)
    (normalized_even k lam z (i+1))).2
  exact ⟨geom_rec (by omega),geom_rec (by omega)⟩

/-- Exact one-parameter residual family; this also shows that no rank is
lost by solving only the consecutive recurrence. -/
theorem normalized_is_residual (k : ℕ) (lam z : ℂ) :
    (∀ i, i ≤ k → EvenSite lam (normalizedRows k lam z) i) ∧
    (∀ i, i < k → OddSite lam (normalizedRows k lam z) i) ∧
    (∀ i, i < k → Chord lam (normalizedRows k lam z) i) ∧
    (normalizedRows k lam z).b (2*k)=z := by
  exact ⟨fun i _ => normalized_even k lam z i, fun i _ => normalized_odd k lam z i,
    fun _ hi => normalized_chord k lam z hi, by simp [normalizedRows,geom]⟩

/-- No independently variable auxiliary row remains after choosing the one
coordinate `b(2k)`. This compares every row on every actual column. -/
theorem all_components_unique {k : ℕ} {lam : ℂ} {f g : FiveRows}
    (fe : ∀ i, i ≤ k → EvenSite lam f i) (fo : ∀ i, i < k → OddSite lam f i)
    (fd : ∀ i, i < k → Chord lam f i)
    (ge : ∀ i, i ≤ k → EvenSite lam g i) (go : ∀ i, i < k → OddSite lam g i)
    (gd : ∀ i, i < k → Chord lam g i) (last : f.b (2*k)=g.b (2*k)) :
    ∀ j, j ≤ 2*k →
      f.b j=g.b j ∧ f.f₁ j=g.f₁ j ∧ f.f₂ j=g.f₂ j ∧ f.f₃ j=g.f₃ j ∧ f.f₄ j=g.f₄ j := by
  intro j hj
  have hb : f.b j=g.b j := by
    rw [residual_first_row fe fo fd j hj, residual_first_row ge go gd j hj, last]
  refine ⟨hb,?_⟩
  let i := j/2
  by_cases par : j%2=0
  · have ji : j=2*i := by dsimp [i]; omega
    rw [ji] at hb ⊢
    have hi : i≤k := by omega
    obtain ⟨h₁,h₂,h₃,h₄⟩ := even_values (fe i hi)
    obtain ⟨g₁,g₂,g₃,g₄⟩ := even_values (ge i hi)
    have he : eps i ≠ 0 := by
      intro hz
      have he := eps_mul_self i
      simp [hz] at he
    exact ⟨mul_left_cancel₀ he (h₁.trans (by rw [g₁,hb])),
      mul_left_cancel₀ he (h₂.trans (by rw [g₂,hb])), h₃.trans g₃.symm,h₄.trans g₄.symm⟩
  · have ji : j=2*i+1 := by dsimp [i]; omega
    rw [ji] at hb ⊢
    have hi : i<k := by omega
    obtain ⟨h₁,h₂,h₃,h₄⟩ := odd_values (fo i hi)
    obtain ⟨g₁,g₂,g₃,g₄⟩ := odd_values (go i hi)
    exact ⟨h₁.trans g₁.symm,h₂.trans g₂.symm,
      h₃.trans (by rw [g₃,hb]),h₄.trans (by rw [g₄,hb])⟩

/-- For any `2*k+1` distinct choices of the paper's parameter lam, the
normalized attainable first-row evaluations span the whole quotient
coordinate space. This handles lam=0 and uses no rank experiment. -/
theorem attainable_rows_span {k : ℕ} {lam : Fin (2*k+1)→ℂ}
    (hlam : Function.Injective lam) :
    Submodule.span ℂ (Set.range (fun i (j : Fin (2*k+1)) =>
      (normalizedRows k (lam i) 1).b j.val)) = ⊤ := by
  let v := fun i => -lam i
  have hv : Function.Injective v := fun _ _ eq => hlam (neg_injective eq)
  let A := Matrix.vandermonde v
  have hn : A.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  let B := A.submatrix id Fin.revPerm
  have hB : B.det ≠ 0 := by
    dsimp [B]
    rw [Matrix.det_permute']
    exact mul_ne_zero (by simp) hn
  have hrow := Matrix.linearIndependent_rows_of_det_ne_zero hB
  have h : LinearIndependent ℂ (fun i (j : Fin (2*k+1)) =>
      (normalizedRows k (lam i) 1).b j.val) := by
    have heq : (fun i (j : Fin (2*k+1)) => (normalizedRows k (lam i) 1).b j.val) =
        (fun i => B i) := by
      funext i j
      simp [B,A,v,Matrix.vandermonde_apply,normalizedRows,geom,Fin.rev,Fin.revPerm]
    rw [heq]
    exact hrow
  exact h.span_eq_top_of_card_eq_finrank' (by simp)

#print axioms normalized_is_residual
#print axioms all_components_unique
#print axioms attainable_rows_span
end RectangularH3.OddBoundary137
