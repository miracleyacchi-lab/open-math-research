import PackedMatPoly1312

namespace RectangularH3.Krylov

open Polynomial
open scoped BigOperators

private def expo {m n q : Nat} (L : Nat)
    (i : Fin m) (j : Fin q) (k l : Fin n) : Nat :=
  i.val*q*L+k.val+(j.val*L+(n-1-l.val))

private theorem same_band1312 {m n q L : Nat} (hL : 2*n-1 ≤ L)
    (a a' : Fin m) (b b' : Fin q) (k l k' l' : Fin n)
    (h : expo L a b k l = expo L a' b' k' l') :
    a = a' ∧ b = b' := by
  have hk := k.isLt
  have hl := l.isLt
  have hk' := k'.isLt
  have hl' := l'.isLt
  have hb := b.isLt
  have hb' := b'.isLt
  have hLp : 0 < L := by omega
  have hqp : 0 < q := by omega
  have hu : k.val+(n-1-l.val) < L := by omega
  have hv : k'.val+(n-1-l'.val) < L := by omega
  have hh : ((a.val*q+b.val)*L+(k.val+(n-1-l.val)))/L =
      ((a'.val*q+b'.val)*L+(k'.val+(n-1-l'.val)))/L := by
    congr 1
    unfold expo at h
    rw [Nat.add_mul, Nat.add_mul]
    omega
  rw [Nat.mul_comm (a.val*q+b.val), Nat.mul_comm (a'.val*q+b'.val),
    Nat.mul_add_div hLp, Nat.mul_add_div hLp, Nat.div_eq_of_lt hu,
    Nat.div_eq_of_lt hv, add_zero, add_zero] at hh
  have ha : a.val = a'.val := by
    have hq := congrArg (fun t : Nat => t/q) hh
    dsimp at hq
    rw [Nat.mul_comm a.val q, Nat.mul_comm a'.val q, Nat.mul_add_div hqp,
      Nat.mul_add_div hqp, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hb',
      add_zero, add_zero] at hq
    exact hq
  exact ⟨Fin.ext ha, Fin.ext (by rw [ha] at hh; omega)⟩

private theorem last_index1312 {m n q L : Nat}
    (a : Fin m) (b : Fin q) (k l l' : Fin n)
    (h : expo L a b k l = expo L a b k l') : l=l' := by
  have hl := l.isLt
  have hl' := l'.isLt
  unfold expo at h
  exact Fin.ext (by omega)

/-- No carries can enter even from the noncentral offsets: a fixed
coefficient belongs to at most one tile block; for each left inner index
there is at most one right inner index. The zero-summand cases are included. -/
theorem spaced_mul_coeff_le1312
    {m n q L M : Nat} (A : Fin m → Fin n → Nat) (B : Fin n → Fin q → Nat)
    (hL : 2*n-1 ≤ L)
    (hA : ∀ i k, A i k ≤ M) (hB : ∀ k j, B k j ≤ M) (t : Nat) :
    ((spacedLeft A q L)*(spacedRight B L)).coeff t ≤ n*(M*M) := by
  classical
  unfold spacedLeft spacedRight
  simp only [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial,
    finsetSum_coeff, coeff_monomial]
  change (∑ a : Fin m, ∑ k : Fin n, ∑ b : Fin q, ∑ l : Fin n,
      if expo L a b k l = t then A a k * B l b else 0) ≤ n*(M*M)
  by_cases h : ∃ (a : Fin m) (k : Fin n) (b : Fin q) (l : Fin n), expo L a b k l=t
  · obtain ⟨a,k,b,l,hEq⟩ := h
    have hBand (a' : Fin m) (k' : Fin n) (b' : Fin q) (l' : Fin n)
        (hx : expo L a' b' k' l'=t) : a'=a ∧ b'=b :=
      same_band1312 hL a' a b' b k' l' k l (hx.trans hEq.symm)
    rw [Finset.sum_eq_single a]
    · calc
        _ ≤ ∑ _k : Fin n, M*M := by
          apply Finset.sum_le_sum
          intro k' _
          rw [Finset.sum_eq_single b]
          · by_cases h' : ∃ l' : Fin n, expo L a b k' l'=t
            · obtain ⟨u,hu⟩ := h'
              rw [Finset.sum_eq_single u]
              · simpa only [if_pos hu] using Nat.mul_le_mul (hA a k') (hB u b)
              · intro l' _ hne
                exact if_neg (fun he => hne (last_index1312 a b k' l' u (he.trans hu.symm)))
              · simp
            · exact (show (∑ l' : Fin n, if expo L a b k' l'=t then A a k'*B l' b else 0) ≤ M*M by
                have hzero (l' : Fin n) : expo L a b k' l'≠t := fun hx => h' ⟨l',hx⟩
                simp [hzero])
          · intro b' _ hne
            apply Finset.sum_eq_zero
            intro l' _
            exact if_neg (fun hx => hne (hBand a k' b' l' hx).2)
          · simp
        _ = n*(M*M) := by simp
    · intro a' _ hne
      apply Finset.sum_eq_zero
      intro k' _
      apply Finset.sum_eq_zero
      intro b' _
      apply Finset.sum_eq_zero
      intro l' _
      exact if_neg (fun hx => hne (hBand a' k' b' l' hx).1)
    · simp
  · have hh (a : Fin m) (k : Fin n) (b : Fin q) (l : Fin n) :
        expo L a b k l ≠ t := fun hx => h ⟨a,k,b,l,hx⟩
    simp [hh]

#print axioms spaced_mul_coeff_le1312
end RectangularH3.Krylov
