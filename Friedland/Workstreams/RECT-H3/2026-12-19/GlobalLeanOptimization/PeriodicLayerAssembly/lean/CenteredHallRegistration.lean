import CenteredHallCyclicMarginals
import Mathlib.Tactic.Ring
namespace RectangularH3.Centered

/-- A cycle of short interval cuts suffices. Longer cuts need not be
checked: the supply window already spans one whole period while
demand occupies no more than one period. -/
theorem hall_registration_of_short_cuts (n : ℕ) (hn : 0<n) (w : ℕ)
    (S D : ℤ → ℤ) (Q : ℤ)
    (hS : Monotone S) (hD : Monotone D)
    (Sp : ∀ j, S (j+n)=S j+Q) (Dp : ∀ j, D (j+n)=D j+Q)
    (short : ∀ (i : Fin n) (l : ℕ), 1≤l → l+w≤n →
      D ((i.val:ℤ)+l)-D i.val≤S ((i.val:ℤ)+l)-S ((i.val:ℤ)-w)) :
    ∃ k : ℤ, (∀ i : Fin n, S ((i.val:ℤ)-w)-D i.val≤k) ∧
      ∀ i : Fin n, k≤S ((i.val:ℤ)+1)-D ((i.val:ℤ)+1) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  apply hall_shift
  intro i j
  let q : ℤ := if i.val≤j.val then j.val else (j.val:ℤ)+n
  have hq : (i.val:ℤ) ≤ q ∧ q < (i.val:ℤ)+n := by
    have hi := i.isLt
    have hj := j.isLt
    dsimp [q]
    split_ifs <;> omega
  have he : S (q+1)-D (q+1)=S ((j.val:ℤ)+1)-D ((j.val:ℤ)+1) := by
    unfold q
    split_ifs
    · rfl
    · rw [show (j.val:ℤ)+n+1=(j.val:ℤ)+1+n by ring,Sp,Dp]
      ring
  let l : ℕ := (q+1-i.val).toNat
  have hl : (l:ℤ)=q+1-i.val := by
    exact Int.toNat_of_nonneg (by have := hq.1; omega)
  have hl1 : 1≤l := by have := hq.1; omega
  have hln : l≤n := by have := hq.2; omega
  have heq : (i.val:ℤ)+l=q+1 := by omega
  have hm : D (q+1)-D i.val≤S (q+1)-S ((i.val:ℤ)-w) := by
    by_cases hs : l+w≤n
    · have h := short i l hl1 hs
      rwa [heq] at h
    · have huw : S ((i.val:ℤ)-w+n)≤S (q+1) := hS (by omega)
      have hud : D (q+1)≤D ((i.val:ℤ)+n) := hD (by omega)
      rw [Sp] at huw
      rw [Dp] at hud
      omega
  rw [← he]
  omega

#print axioms hall_registration_of_short_cuts
end RectangularH3.Centered
