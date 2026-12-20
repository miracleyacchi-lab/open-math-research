import CenteredActualPhase
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace RectangularH3.Centered.PhasePrimitive

theorem signedPrefix_as_sum (f : ℕ → ℤ) (n : ℕ) :
    signedPrefix f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [signedPrefix]
  | succ n ih => rw [signedPrefix, ih, Finset.sum_range_succ]

theorem floorStep_telescope (a x n : ℕ) :
    (∑ i ∈ Finset.range n, (floorStep a x i : ℤ)) = (n*x/a : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold floorStep
    have hh : n*x/a ≤ (n+1)*x/a :=
      Nat.div_le_div_right (Nat.mul_le_mul_right x (by omega))
    omega

theorem range_rotate_one (f : ℕ → ℤ) (a : ℕ) (h : f a=f 0) :
    (∑ i ∈ Finset.range a, f (i+1)) = ∑ i ∈ Finset.range a, f i := by
  have h1 := Finset.sum_range_succ f a
  have h2 := Finset.sum_range_succ' f a
  rw [h] at h1
  omega

theorem range_rotate_two (f : ℕ → ℤ) (a : ℕ) (h : ∀ i, f (i+a)=f i) :
    (∑ i ∈ Finset.range a, f (i+2)) = ∑ i ∈ Finset.range a, f i := by
  have h1 := range_rotate_one f a (by simpa using h 0)
  have h2 := range_rotate_one (fun i => f (i+1)) a (by simpa [Nat.add_comm] using h 1)
  simpa [Nat.add_assoc] using h2.trans h1

theorem actual_paired_total_balance {a b c r : ℕ}
    (ha : 0<a) (hab : 2≤a+b+c)
    (hpos : a*b*c≤r*(a+b+c-2)) :
    signedPrefix (pairedDiscrepancy a b c r) a = 0 := by
  let M := fun i => (floorStep a r i : ℤ)
  let S := fun i => (floorStep a (criticalSlack a b c r) i : ℤ)
  let F := fun i => M i * M i - b*M i
  let J := fun i => M i * M (i+1)
  have hm (i : ℕ) : M (i+a)=M i := by
    dsimp only [M]
    rw [floorStep_period ha (q:=r) rfl]
  have hs (i : ℕ) : S (i+a)=S i := by
    dsimp only [S]
    rw [floorStep_period ha (q:=criticalSlack a b c r) rfl]
  have hf (i : ℕ) : F (i+a)=F i := by
    dsimp only [F]
    rw [hm]
  have hj (i : ℕ) : J (i+a)=J i := by
    dsimp only [J]
    rw [hm,show i+a+1 = (i+1)+a by omega,hm]
  have hM : (∑ i ∈ Finset.range a, M i) = (r : ℤ) := by
    dsimp only [M]
    rw [floorStep_telescope, Nat.mul_div_cancel_left _ ha]
  have hS : (∑ i ∈ Finset.range a, S i) = (criticalSlack a b c r : ℤ) := by
    dsimp only [S]
    rw [floorStep_telescope, Nat.mul_div_cancel_left _ ha]
  have hpt (i : ℕ) : pairedDiscrepancy a b c r i =
      F i - F (i+2) + J i - J (i+1) + ((c:ℤ)-1)*M (i+2) + ((b:ℤ)-1)*M (i+1) +
        ((r:ℤ)-b*c) - S (i+2) := by
    dsimp only [pairedDiscrepancy,F,J,M,S]
    ring
  rw [signedPrefix_as_sum]
  simp_rw [hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, range_rotate_two F a hf,
    range_rotate_two S a hs, range_rotate_two M a hm,
    range_rotate_one J a (by simpa using hj 0),
    range_rotate_one M a (by simpa using hm 0), hM,hS,sub_self,zero_add]
  unfold criticalSlack
  rw [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_sub hab]
  push_cast
  ring

theorem actual_paired_target_period {a b c r : ℕ}
    (ha : 0<a) (hab : 2≤a+b+c)
    (hpos : a*b*c≤r*(a+b+c-2)) (shift : ℤ) (i : ℕ) :
    signedPrefix (pairedDiscrepancy a b c r) (i+a/(Nat.gcd a r)+1)+shift =
      signedPrefix (pairedDiscrepancy a b c r) (i+1)+shift :=
  pairedCenteredTarget_period ha (actual_paired_total_balance ha hab hpos) shift i

#print axioms actual_paired_total_balance
#print axioms actual_paired_target_period
end RectangularH3.Centered.PhasePrimitive
