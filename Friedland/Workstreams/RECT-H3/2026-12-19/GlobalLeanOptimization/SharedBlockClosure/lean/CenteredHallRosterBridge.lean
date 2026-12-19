import CenteredHallRegisteredSlots
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
namespace RectangularH3.Centered

/-- Prefixes come from the actual sender/receiver multiplicities. Neither
    a cut potential nor a transport matrix is part of the input. -/
def rosterHallPrefix {n : ℕ} (hn : 0<n) (M : Fin n → ℕ) (x : Fin n) : ℤ :=
  ∑ j ∈ Finset.range x.val, (M (hallResidue n hn j) : ℤ)

def rosterHallTotal {n : ℕ} (hn : 0<n) (M : Fin n → ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, (M (hallResidue n hn j) : ℤ)

theorem hallResidue_coe_fin {n : ℕ} (hn : 0<n) (x : Fin n) :
    hallResidue n hn (x.val : ℤ)=x := by
  have h₀ : 0≤(x.val:ℤ) := by positivity
  have h₁ : (x.val:ℤ)<(n:ℤ) := by exact_mod_cast x.isLt
  apply Fin.ext
  simp [hallResidue,Int.emod_eq_of_lt h₀ h₁]

private theorem rosterHallPrefix_le {n : ℕ} (hn : 0<n) (M : Fin n → ℕ)
    {i j : ℕ} (hij : i≤j) :
    (∑ x ∈ Finset.range i, (M (hallResidue n hn x) : ℤ)) ≤
      ∑ x ∈ Finset.range j, (M (hallResidue n hn x) : ℤ) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
  intros
  positivity

theorem rosterHallLift_monotone {n : ℕ} (hn : 0<n) (M : Fin n → ℕ) :
    Monotone (hallLift n hn (rosterHallPrefix hn M) (rosterHallTotal hn M)) := by
  apply hallLift_monotone
  · intro i j hij
    exact rosterHallPrefix_le hn M hij
  · exact Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  · intro i j
    have h₀ : 0≤rosterHallPrefix hn M j := Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)
    have h₁ : rosterHallPrefix hn M i≤rosterHallTotal hn M := rosterHallPrefix_le hn M i.isLt.le
    omega

theorem rosterHallLift_cast {n : ℕ} (hn : 0<n) (M : Fin n → ℕ) (j : ℕ) (hj : j≤n) :
    hallLift n hn (rosterHallPrefix hn M) (rosterHallTotal hn M) (j:ℤ) =
      ∑ x ∈ Finset.range j, (M (hallResidue n hn x) : ℤ) := by
  have hp : 0<(n:ℤ) := by exact_mod_cast hn
  rcases lt_or_eq_of_le hj with h | he
  · have h₀ : 0≤(j:ℤ) := by positivity
    have h₁ : (j:ℤ)<(n:ℤ) := by exact_mod_cast h
    have he := hallResidue_coe_fin hn (⟨j,h⟩ : Fin n)
    simp [hallLift, he, Int.ediv_eq_zero_of_lt h₀ h₁, rosterHallPrefix]
  · subst j
    have h₀ : hallResidue n hn (n:ℤ)=⟨0,hn⟩ := by
      apply Fin.ext
      simp [hallResidue]
    simp [hallLift,h₀,Int.ediv_self (ne_of_gt hp),rosterHallPrefix,rosterHallTotal]

theorem rosterHallLift_succ {n : ℕ} (hn : 0<n) (M : Fin n → ℕ) (i : ℤ) :
    hallLift n hn (rosterHallPrefix hn M) (rosterHallTotal hn M) (i+1) -
      hallLift n hn (rosterHallPrefix hn M) (rosterHallTotal hn M) i =
        (M (hallResidue n hn i):ℤ) := by
  let j := hallResidue n hn i
  let q := i/(n:ℤ)
  have h : i=(j.val:ℤ)+q*n := hallLift_rep n hn i
  conv_lhs =>
    rw [h, show (j.val:ℤ)+q*n+1=((j.val+1 : ℕ):ℤ)+q*n by push_cast; ring,
      hallLift_translate,hallLift_translate,
      rosterHallLift_cast hn M (j.val+1) j.isLt,
      rosterHallLift_cast hn M j.val j.isLt.le,Finset.sum_range_succ]
  change _ = (M j : ℤ)
  rw [hallResidue_coe_fin hn j]
  omega

theorem rosterHallLift_interval {n : ℕ} (hn : 0<n) (M : Fin n → ℕ) (i : ℤ) (l : ℕ) :
    hallLift n hn (rosterHallPrefix hn M) (rosterHallTotal hn M) (i+l) -
      hallLift n hn (rosterHallPrefix hn M) (rosterHallTotal hn M) i =
        ∑ j ∈ Finset.range l, (M (hallResidue n hn (i+j)) : ℤ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ,
      show i+((l:ℤ)+1)=i+l+1 by ring,← ih,← rosterHallLift_succ hn M (i+l)]
    ring

/-- The one extra cut in the periodic transport interface needs no check:
    if the supply window is one full lap, its total dominates the demand. -/
theorem hall_roster_short_cut {n : ℕ} (hn : 0<n) (S D : Fin n→ℕ)
    (hT : rosterHallTotal hn D=rosterHallTotal hn S) (w : ℕ)
    (hp : ∀ (i : Fin n) (l : ℕ), 1≤l → l+w<n →
      (∑ j ∈ Finset.range l, (D (hallResidue n hn ((i.val:ℤ)+j)):ℤ)) ≤
        ∑ j ∈ Finset.range (l+w), (S (hallResidue n hn ((i.val:ℤ)-w+j)):ℤ))
    (i : Fin n) (l : ℕ) (hl : 1≤l) (hlw : l+w≤n) :
    hallLift n hn (rosterHallPrefix hn D) (rosterHallTotal hn S) ((i.val:ℤ)+l) -
        hallLift n hn (rosterHallPrefix hn D) (rosterHallTotal hn S) i.val ≤
    hallLift n hn (rosterHallPrefix hn S) (rosterHallTotal hn S) ((i.val:ℤ)+l) -
        hallLift n hn (rosterHallPrefix hn S) (rosterHallTotal hn S) ((i.val:ℤ)-w) := by
  have hd : hallLift n hn (rosterHallPrefix hn D) (rosterHallTotal hn S) =
      hallLift n hn (rosterHallPrefix hn D) (rosterHallTotal hn D) := by rw [hT]
  rw [hd]
  rcases lt_or_eq_of_le hlw with he | he
  · have hlhs := rosterHallLift_interval hn D (i.val:ℤ) l
    have hrhs := rosterHallLift_interval hn S ((i.val:ℤ)-w) (l+w)
    rw [show (i.val:ℤ)-w+((l+w:ℕ):ℤ)=(i.val:ℤ)+l by push_cast; ring] at hrhs
    rw [hlhs,hrhs]
    exact hp i l hl he
  · have h₁ : (i.val:ℤ)-w+1*n=(i.val:ℤ)+l := by
      have he' : (l:ℤ)+w=n := by exact_mod_cast he
      omega
    have hfull := hallLift_translate n hn (rosterHallPrefix hn S) (rosterHallTotal hn S)
      ((i.val:ℤ)-w) 1
    rw [h₁] at hfull
    have h₂ : (i.val:ℤ)+l≤(i.val:ℤ)+1*n := by
      have : (l:ℤ)≤n := by exact_mod_cast (show l≤n by omega)
      omega
    have hm := rosterHallLift_monotone hn D h₂
    rw [hallLift_translate] at hm
    rw [hfull]
    omega

#print axioms rosterHallLift_interval
#print axioms hall_roster_short_cut
end RectangularH3.Centered
