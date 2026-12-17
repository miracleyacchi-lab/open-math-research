import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Exact five-row calculation in the 2D block of BOUNDARY, with zero-based
columns. The two equations at a chord are literal evaluations of the same
exterior first vector on three consecutive third columns. -/
namespace RectangularH3.OddBoundary137

open Complex

structure FiveRows where
  b : ℕ → ℂ
  f₁ : ℕ → ℂ
  f₂ : ℕ → ℂ
  f₃ : ℕ → ℂ
  f₄ : ℕ → ℂ

def eps (i : ℕ) : ℂ := (-1) ^ i

private lemma eps_succ (i : ℕ) : eps (i+1) = -eps i := by simp [eps, pow_succ]

lemma eps_mul_self (i : ℕ) : eps i * eps i = 1 := by
  unfold eps
  rw [← mul_pow]
  simp

private def eval₁ (s : ℂ) (f : FiveRows) (j : ℕ) : ℂ :=
  f.b j - s * f.f₁ j + f.f₃ j + f.f₄ j

private def eval₂ (lam s : ℂ) (f : FiveRows) (j : ℕ) : ℂ :=
  lam * f.b j + s * f.f₂ j + f.f₃ j - f.f₄ j

/-- Exterior evaluations on a single even column: first vectors
`x₀+eps(i)(x₁+x₂)` and `x₃+x₄`. -/
def EvenSite (lam : ℂ) (f : FiveRows) (i : ℕ) : Prop :=
  f.b (2*i) + eps i*f.f₁ (2*i) = 0 ∧ lam*f.b (2*i) + eps i*f.f₂ (2*i) = 0 ∧
    f.f₃ (2*i) + f.f₄ (2*i) = 0 ∧ f.f₃ (2*i) - f.f₄ (2*i) = 0

/-- Exterior evaluations on an odd column: first vectors
`x₁+x₂` and `x₀-x₃+x₄/3`. -/
def OddSite (lam : ℂ) (f : FiveRows) (i : ℕ) : Prop :=
  f.f₁ (2*i+1) = 0 ∧ f.f₂ (2*i+1) = 0 ∧
    f.b (2*i+1) - f.f₃ (2*i+1) + f.f₄ (2*i+1)/3 = 0 ∧
    lam*f.b (2*i+1) - f.f₃ (2*i+1) - f.f₄ (2*i+1)/3 = 0

/-- The third vector is `e(2i)+e(2i+1)+e(2i+2)`, and the first vector is
`x₀+eps(i)(-x₁+x₂)+x₃+x₄`. -/
def Chord (lam : ℂ) (f : FiveRows) (i : ℕ) : Prop :=
  eval₁ (eps i) f (2*i) + eval₁ (eps i) f (2*i+1) +
    eval₁ (eps i) f (2*i+2) = 0 ∧
  eval₂ lam (eps i) f (2*i) + eval₂ lam (eps i) f (2*i+1) +
    eval₂ lam (eps i) f (2*i+2) = 0

theorem even_values {lam : ℂ} {f : FiveRows} {i : ℕ} (h : EvenSite lam f i) :
    eps i * f.f₁ (2*i) = - f.b (2*i) ∧
    eps i * f.f₂ (2*i) = - lam * f.b (2*i) ∧
    f.f₃ (2*i) = 0 ∧ f.f₄ (2*i) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination h₃/2 + h₄/2
  · linear_combination h₃/2 - h₄/2

theorem odd_values {lam : ℂ} {f : FiveRows} {i : ℕ} (h : OddSite lam f i) :
    f.f₁ (2*i+1) = 0 ∧ f.f₂ (2*i+1) = 0 ∧
    f.f₃ (2*i+1) = (1+lam)*f.b (2*i+1)/2 ∧
    f.f₄ (2*i+1) = 3*(lam-1)*f.b (2*i+1)/2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  refine ⟨h₁,h₂,?_,?_⟩
  · linear_combination -h₃/2 -h₄/2
  · linear_combination 3*h₃/2 -3*h₄/2

/-- Exact equivalence, not just one implication: the two exterior chord
rows give the two consecutive recurrence equations with the same lam. -/
theorem chord_iff_recurrence {lam : ℂ} {f : FiveRows} {i : ℕ}
    (h₀ : EvenSite lam f i) (h₁ : OddSite lam f i) (h₂ : EvenSite lam f (i+1)) :
    Chord lam f i ↔ f.b (2*i) + lam*f.b (2*i+1) = 0 ∧
      f.b (2*i+1) + lam*f.b (2*i+2) = 0 := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := even_values h₀
  obtain ⟨b₁,b₂,b₃,b₄⟩ := odd_values h₁
  obtain ⟨c₁,c₂,c₃,c₄⟩ := even_values h₂
  rw [show 2*(i+1)=2*i+2 by omega, eps_succ] at c₁ c₂
  rw [show 2*(i+1)=2*i+2 by omega] at c₃ c₄
  have c₁' : eps i*f.f₁ (2*i+2)=f.b (2*i+2) := by linear_combination -c₁
  have c₂' : eps i*f.f₂ (2*i+2)=lam*f.b (2*i+2) := by linear_combination -c₂
  unfold Chord eval₁ eval₂
  rw [a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄,c₁',c₂',c₃,c₄]
  constructor
  · rintro ⟨g₁,g₂⟩
    exact ⟨by linear_combination g₁/2, by linear_combination g₂/2⟩
  · rintro ⟨g₁,g₂⟩
    exact ⟨by linear_combination 2*g₁, by linear_combination 2*g₂⟩

/-- The canonical recurrence holds at every consecutive pair. -/
theorem all_recurrences {k : ℕ} {lam : ℂ} {f : FiveRows}
    (e : ∀ i, i ≤ k → EvenSite lam f i) (o : ∀ i, i < k → OddSite lam f i)
    (d : ∀ i, i < k → Chord lam f i) :
    ∀ j, j<2*k → f.b j + lam*f.b (j+1)=0 := by
  intro j hj
  let i := j/2
  have hi : i<k := by dsimp [i]; omega
  have h := (chord_iff_recurrence (e i (by omega)) (o i hi) (e (i+1) (by omega))).1 (d i hi)
  by_cases he : j % 2=0
  · have heq : j=2*i := by dsimp [i]; omega
    rw [heq]
    exact h.1
  · have heq : j=2*i+1 := by dsimp [i]; omega
    rw [heq]
    exact h.2

/-- Solving the recurrence uses no division by the pencil parameter:
even the specialization lam=0 is included. -/
theorem backwards_geometric {N : ℕ} {lam : ℂ} {b : ℕ → ℂ}
    (h : ∀ j, j<N → b j + lam*b (j+1)=0) :
    ∀ j, j ≤ N → b j = (-lam)^(N-j) * b N := by
  have aux : ∀ n, n ≤ N → b (N-n) = (-lam)^n * b N := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hr := h (N-(n+1)) (by omega)
      rw [show N-(n+1)+1=N-n by omega, ih (by omega)] at hr
      rw [pow_succ]
      linear_combination hr
  intro j hj
  simpa [show N-(N-j)=j by omega] using aux (N-j) (by omega)

/-- Every genuine residual has the displayed evaluation on its first row. -/
theorem residual_first_row {k : ℕ} {lam : ℂ} {f : FiveRows}
    (e : ∀ i, i ≤ k → EvenSite lam f i) (o : ∀ i, i < k → OddSite lam f i)
    (d : ∀ i, i < k → Chord lam f i) (j : ℕ) (hj : j ≤ 2*k) :
    f.b j = (-lam)^(2*k-j) * f.b (2*k) :=
  backwards_geometric (all_recurrences e o d) j hj

#print axioms chord_iff_recurrence
#print axioms residual_first_row
end RectangularH3.OddBoundary137
