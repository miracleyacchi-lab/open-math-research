import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Unbalanced-chain manuscript §§4.1–4.2. The rows and columns in LOW
are the swapped indices of the reduced array. No rank premise is used.
The right coefficients include their transpose in these formulas. -/
namespace ResearchVerification.Friedland.RectH2.SecondaryPencil
open Matrix Finset
variable {H K N W R : Type} [Fintype K] [Fintype N] [Semiring R]
set_option maxHeartbeats 1000000

def atIndex {E : Type} [Zero E] (k : ℕ) (A : E) : ℕ → E :=
  fun i => if i=k then A else 0

def diagSum (d : ℕ) (P : ℕ → Matrix H K R) (X : Matrix K N R)
    (D : ℕ → Matrix N W R) : Matrix H W R :=
  ∑ i ∈ range (d+1), P i * X * D (d-i)

variable (P₀ P₁ P₂ : Matrix H K R) (X : Matrix K N R)
  (D₀ D₁ D₂ : Matrix N W R)

theorem add_left (d : ℕ) (P Q : ℕ → Matrix H K R) (Y : Matrix K N R)
    (D : ℕ → Matrix N W R) :
    diagSum d (P+Q) Y D = diagSum d P Y D + diagSum d Q Y D := by
  simp only [diagSum,Pi.add_apply,Matrix.add_mul,Finset.sum_add_distrib]

theorem one_index (d j : ℕ) (P : Matrix H K R) (Y : Matrix K N R)
    (D : ℕ → Matrix N W R) :
    diagSum d (atIndex j P) Y D = if j≤d then P * Y * D (d-j) else 0 := by
  unfold diagSum
  by_cases hj : j≤d
  · rw [if_pos hj, Finset.sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp [atIndex]
    · intro i _ hi
      simp [atIndex,hi]
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    have h := mem_range.mp hi
    simp [atIndex,show i≠j by omega]

def high (P₀ P₁ P₂ : Matrix H K R) :=
  atIndex 3 P₀ + atIndex 4 P₁ + atIndex 1 P₂

def low (P₀ P₁ P₂ : Matrix H K R) :=
  atIndex 2 P₀ + atIndex 1 P₁ + atIndex 0 P₂

theorem high_long (t : ℕ) (ht : 3≤t) :
    diagSum (t+1) (high P₀ P₁ P₂) X
      (atIndex (t-2) D₀ + atIndex (t-3) D₁ + atIndex t D₂) =
      P₀*X*D₀ + P₁*X*D₁ + P₂*X*D₂ := by
  simp only [high,add_left,one_index,Pi.add_apply]
  simp (disch := omega) only [atIndex,if_pos,if_neg]
  simp

theorem high_short (t : ℕ) (ht : 3≤t) :
    diagSum t (high P₀ P₁ P₂) X (atIndex (t-1) D₀ + atIndex t D₁) = P₂*X*D₀ ∧
    diagSum (t+1) (high P₀ P₁ P₂) X (atIndex (t-1) D₀ + atIndex t D₁) = P₂*X*D₁ := by
  simp only [high,add_left,one_index,Pi.add_apply]
  by_cases h : 4≤t <;> simp (disch := omega) only [atIndex,if_pos,if_neg] <;> simp

theorem low_long (t : ℕ) (ht : 3≤t) :
    diagSum (t-1) (low P₀ P₁ P₂) X
      (atIndex (t-3) D₀ + atIndex (t-2) D₁ + atIndex (t-1) D₂) =
      P₀*X*D₀ + P₁*X*D₁ + P₂*X*D₂ := by
  simp only [low,add_left,one_index,Pi.add_apply]
  simp (disch := omega) only [atIndex,if_pos,if_neg]
  simp

theorem low_short (t : ℕ) (ht : 3≤t) :
    diagSum (t-1) (low P₀ P₁ P₂) X (atIndex (t-1) D₀ + atIndex t D₁) = P₂*X*D₀ ∧
    diagSum t (low P₀ P₁ P₂) X (atIndex (t-1) D₀ + atIndex t D₁) =
      P₁*X*D₀ + P₂*X*D₁ := by
  simp only [low,add_left,one_index,Pi.add_apply]
  simp (disch := omega) only [atIndex,if_pos,if_neg]
  simp

theorem middle (t : ℕ) (ht : 3≤t) :
    diagSum t (atIndex t P₂) X
      (atIndex (t-1) D₀ + atIndex t D₁ + atIndex 0 D₂) = P₂*X*D₂ := by
  simp only [one_index,Pi.add_apply]
  simp (disch := omega) only [atIndex,if_pos,if_neg]
  simp
/-- The P₁ term in LOW factors through the first short equation;
the kernel is exactly the kernel for the two prescribed short outputs. -/
theorem low_eliminate [Fintype H] (t : ℕ) (ht : 3≤t) (L : Matrix H H R)
    (hf : P₁=L*P₂) :
    (diagSum (t-1) (low P₀ P₁ P₂) X (atIndex (t-1) D₀ + atIndex t D₁) = 0 ∧
     diagSum t (low P₀ P₁ P₂) X (atIndex (t-1) D₀ + atIndex t D₁) = 0) ↔
    P₂*X*D₀=0 ∧ P₂*X*D₁=0 := by
  obtain ⟨h₁,h₂⟩ := low_short P₀ P₁ P₂ X D₀ D₁ t ht
  rw [h₁,h₂,hf]
  apply and_congr_right
  intro h
  rw [Matrix.mul_assoc L P₂ X,Matrix.mul_assoc L (P₂*X) D₀,h,Matrix.mul_zero,zero_add]

#print axioms low_eliminate
#print axioms high_long
#print axioms high_short
#print axioms low_long
#print axioms low_short
#print axioms middle
end ResearchVerification.Friedland.RectH2.SecondaryPencil
