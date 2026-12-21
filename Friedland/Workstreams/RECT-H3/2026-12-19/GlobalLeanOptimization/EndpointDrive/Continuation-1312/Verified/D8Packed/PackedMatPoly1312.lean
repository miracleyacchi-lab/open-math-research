import G29KrylovPackedPolynomial

namespace RectangularH3.Krylov
open Polynomial
open scoped BigOperators

noncomputable def spacedLeft {m n : Nat} (A : Fin m → Fin n → Nat) (q L : Nat) : Nat[X] :=
  ∑ i : Fin m, ∑ k : Fin n, monomial (i.val*q*L+k.val) (A i k)

noncomputable def spacedRight {q n : Nat} (B : Fin n → Fin q → Nat) (L : Nat) : Nat[X] :=
  ∑ j : Fin q, ∑ k : Fin n, monomial (j.val*L+(n-1-k.val)) (B k j)

private theorem central_exponents {m n q L : Nat} (hL : 2*n-1 ≤ L)
    (i a : Fin m) (j b : Fin q) (k l : Fin n)
    (he : a.val*q*L+k.val+(b.val*L+(n-1-l.val)) =
      (i.val*q+j.val)*L+(n-1)) :
    a = i ∧ b = j ∧ k = l := by
  have hn := k.isLt
  have hl := l.isLt
  have hq := j.isLt
  have hb := b.isLt
  have hLp : 0 < L := by omega
  have hqp : 0 < q := by omega
  have hu : k.val + (n-1-l.val) < L := by omega
  have hv : n-1 < L := by omega
  have hh : ((a.val*q+b.val)*L + (k.val+(n-1-l.val)))/L =
      ((i.val*q+j.val)*L+(n-1))/L := by
    congr 1
    rw [Nat.add_mul]
    omega
  rw [Nat.mul_comm (a.val*q+b.val), Nat.mul_comm (i.val*q+j.val),
    Nat.mul_add_div hLp, Nat.mul_add_div hLp, Nat.div_eq_of_lt hu,
    Nat.div_eq_of_lt hv, add_zero, add_zero] at hh
  have hai : a.val = i.val := by
    have h := congrArg (fun t : Nat => t / q) hh
    rw [Nat.mul_comm a.val q, Nat.mul_comm i.val q, Nat.mul_add_div hqp,
      Nat.mul_add_div hqp, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hq, add_zero, add_zero] at h
    exact h
  have hab : b.val = j.val := by rw [hai] at hh; omega
  exact ⟨Fin.ext hai, Fin.ext hab, Fin.ext (by rw [hai,hab,Nat.add_mul] at he; omega)⟩

theorem spaced_mul_central_coeff1312 {m n q L : Nat}
    (A : Fin m → Fin n → Nat) (B : Fin n → Fin q → Nat)
    (hL : 2*n-1 ≤ L) (i : Fin m) (j : Fin q) :
    ((spacedLeft A q L)*(spacedRight B L)).coeff ((i.val*q+j.val)*L+(n-1)) =
      ∑ k : Fin n, A i k * B k j := by
  classical
  unfold spacedLeft spacedRight
  simp only [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial,
    finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single l]
      · rw [if_pos]
        rw [Nat.add_mul]
        have h := l.isLt
        omega
      · intro k _ hne
        exact if_neg (fun h => hne (central_exponents hL i i j j k l h).2.2)
      · simp
    · intro a _ hne
      apply Finset.sum_eq_zero
      intro k _
      exact if_neg (fun h => hne (central_exponents hL i a j j k l h).1)
    · simp
  · intro b _ hne
    apply Finset.sum_eq_zero
    intro l _
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro k _
    exact if_neg (fun h => hne (central_exponents hL i a j b k l h).2.1)
  · simp

#print axioms spaced_mul_central_coeff1312
end RectangularH3.Krylov
