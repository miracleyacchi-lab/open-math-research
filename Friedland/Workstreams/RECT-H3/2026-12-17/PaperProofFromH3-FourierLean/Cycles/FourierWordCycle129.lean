import FourierCycleZero129
import FourierFloorWords129

namespace RectangularH3.Fourier129

open scoped Nat BigOperators

def sourceWord (e b s d k i j : ℕ) : Prop :=
  floorWord e s (k+j) ≠ 0 ∧ floorWord b d (i+j) ≠ 0

def sinkWord (e b s d k i j : ℕ) : Prop :=
  floorWord e s (k+j) = 0 ∧ floorWord b d (i+j) = 0

private theorem floorWord_period_mul {m n : ℕ} (hm : 0<m) (j q : ℕ) :
    floorWord m n (j+q*m) = floorWord m n j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,floorWord_periodic hm,ih]

theorem sourceWord_periodic {e b s d : ℕ} (he : 0<e) (hb : 0<b) (k i j : ℕ) :
    sourceWord e b s d k i (j+e*b) ↔ sourceWord e b s d k i j := by
  have hk : floorWord e s (k+(j+e*b)) = floorWord e s (k+j) := by
    rw [← Nat.add_assoc,Nat.mul_comm e b,floorWord_period_mul he]
  have hi : floorWord b d (i+(j+e*b)) = floorWord b d (i+j) := by
    rw [← Nat.add_assoc,floorWord_period_mul hb]
  unfold sourceWord
  rw [hk,hi]

theorem sinkWord_periodic {e b s d : ℕ} (he : 0<e) (hb : 0<b) (k i j : ℕ) :
    sinkWord e b s d k i (j+e*b) ↔ sinkWord e b s d k i j := by
  have hk : floorWord e s (k+(j+e*b)) = floorWord e s (k+j) := by
    rw [← Nat.add_assoc,Nat.mul_comm e b,floorWord_period_mul he]
  have hi : floorWord b d (i+(j+e*b)) = floorWord b d (i+j) := by
    rw [← Nat.add_assoc,floorWord_period_mul hb]
  unfold sinkWord
  rw [hk,hi]

theorem signed_word_window {e b s d : ℕ} (he : 0<e) (hb : 0<b)
    (hs : s≤e) (hd : d≤b) (hbudget : s*b+d*e≤e*b) (k i j N : ℕ) :
    (∑ r ∈ Finset.range N,
      eventWeight (sourceWord e b s d k i) (sinkWord e b s d k i) (j+r)) ≤ 1 := by
  classical
  have hpoint (r : ℕ) :
      eventWeight (sourceWord e b s d k i) (sinkWord e b s d k i) (j+r) =
        (floorWord e s (k+j+r) : ℤ)+(floorWord b d (i+j+r) : ℤ)-1 := by
    have h1 := floorWord_le_one (j:=k+j+r) he hs
    have h2 := floorWord_le_one (j:=i+j+r) hb hd
    have h1' : floorWord e s (k+j+r) = 0 ∨ floorWord e s (k+j+r) = 1 := by omega
    have h2' : floorWord b d (i+j+r) = 0 ∨ floorWord b d (i+j+r) = 1 := by omega
    rcases h1' with h1'|h1' <;> rcases h2' with h2'|h2' <;>
      simp [eventWeight,sourceWord,sinkWord,← Nat.add_assoc,h1',h2']
  have hx : ((∑ r ∈ Finset.range N, floorWord e s (k+j+r) : ℕ) : ℤ) ≤
      ((N*s ⌈/⌉ e : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (floorWord_window he (k+j) N)
  have hy : ((∑ r ∈ Finset.range N, floorWord b d (i+j+r) : ℕ) : ℤ) ≤
      ((N*d ⌈/⌉ b : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (floorWord_window hb (i+j) N)
  have hz : ((N*s ⌈/⌉ e : ℕ) : ℤ) + ((N*d ⌈/⌉ b : ℕ) : ℤ) ≤ (N : ℤ)+1 := by
    exact_mod_cast ceil_window_pair129 he hb hs hd hbudget N
  simp_rw [hpoint,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [← Nat.cast_sum,← Nat.cast_sum]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  omega

/-- Exact attachment of the balanced two words to the homogeneous
source/sink recurrence. The final return-product inequality is left
as the explicit premise supplied by the monomial calculation. -/
theorem coded_word_cycle_zero {K : Type*} [Field K] {e b s d : ℕ}
    (he : 0<e) (hb : 0<b) (hs : s≤e) (hd : d≤b)
    (hbudget : s*b+d*e≤e*b) (k i : ℕ)
    (h A : ℕ → K) (hhper : ∀ j, h (j+e*b)=h j)
    (hsink : ∀ j, sinkWord e b s d k i (j+1) → h j = 0 ∧ h (j+1) = 0)
    (hstep : ∀ j, ¬sourceWord e b s d k i (j+1) →
      ¬sinkWord e b s d k i (j+1) → A (j+1) ≠ 0 ∧ h (j+1)=A (j+1)*h j)
    (hreturn : (∀ j, ¬sourceWord e b s d k i j) → (∀ j, ¬sinkWord e b s d k i j) →
      (∏ r ∈ Finset.range (e*b), A (r+1)) ≠ 1) :
    ∀ j, h j=0 := by
  apply cyclic_zero (sourceWord e b s d k i) (sinkWord e b s d k i)
    h A (e*b) (Nat.mul_pos he hb)
    (sourceWord_periodic he hb k i) (sinkWord_periodic he hb k i) hhper
    ?_ (signed_word_window he hb hs hd hbudget k i) hsink hstep hreturn
  intro j hS hT
  exact hS.1 hT.1

/-- The stationary Fourier choice of the second word meets the density
inequality, including d=0. -/
theorem floorWord_density129 {e b s : ℕ} (hs : s≤e) :
    s*b + (b*(e-s)/e)*e ≤ e*b := by
  have hd := Nat.div_mul_le_self (b*(e-s)) e
  calc
    _ ≤ s*b+b*(e-s) := Nat.add_le_add_left hd _
    _ = b*(s+(e-s)) := by rw [Nat.mul_add,Nat.mul_comm b s]
    _ = _ := by rw [Nat.add_sub_of_le hs,Nat.mul_comm]

#print axioms signed_word_window
#print axioms coded_word_cycle_zero
#print axioms floorWord_density129
end RectangularH3.Fourier129
