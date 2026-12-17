import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

/-! Exact largest-remainder bounds without sorting. Any requested-size
subset of positive remainders suffices for the bounds used in THIRD_GAP. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators
variable {G : Type} [Fintype G]

theorem exact_proportional_round103
    (Z : G → ℕ) (N T : ℕ) (ht : 0<T) (hs : (∑ g, Z g)=T) :
    ∃ Q : G → ℕ, (∑ g, Q g)=N ∧ ∀ g,
      (N*Z g)/T ≤ Q g ∧ Q g ≤ (N*Z g+T-1)/T ∧
      N*Z g < T*(Q g+1) ∧ T*Q g < N*Z g+T := by
  classical
  let q (g : G) := N*Z g/T
  let r (g : G) := N*Z g%T
  let good := Finset.univ.filter (fun g => 0<r g)
  have qr (g : G) : T*q g+r g=N*Z g := Nat.div_add_mod _ _
  have rlt (g : G) : r g<T := Nat.mod_lt _ ht
  have calcSum : T*(∑ g, q g)+(∑ g, r g)=N*T := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    simp_rw [qr]
    rw [←Finset.mul_sum,hs]
  have qsum : (∑ g,q g) ≤ N := by
    have h : (∑ g,q g)*T ≤ N*T := by
      rw [Nat.mul_comm (∑ g,q g) T]
      omega
    exact Nat.le_of_mul_le_mul_right h ht
  let deficit := N-∑ g,q g
  have hbalance : (∑ g,q g)+deficit=N := Nat.add_sub_of_le qsum
  have rem : (∑ g,r g)=T*deficit := by
    have h := congrArg (T*·) hbalance
    rw [Nat.mul_add,Nat.mul_comm T N] at h
    omega
  have remBound : (∑ g,r g)≤T*good.card := by
    calc
      _ ≤ ∑ g, if g∈good then T else 0 := by
        apply Finset.sum_le_sum
        intro g _
        by_cases h : g ∈ good
        · simpa only [if_pos h] using (rlt g).le
        · have hr : r g = 0 := by
            by_contra! hh
            exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero hh⟩)
          simp only [if_neg h,hr,le_refl]
      _ = T*good.card := by
        rw [←Finset.sum_filter]
        simp [Nat.mul_comm]
  have hdef : deficit≤good.card := by
    rw [rem,Nat.mul_comm T deficit,Nat.mul_comm T good.card] at remBound
    exact Nat.le_of_mul_le_mul_right remBound ht
  obtain ⟨up,hup,hcard⟩ := Finset.exists_subset_card_eq hdef
  let Q (g : G) := q g + if g ∈ up then 1 else 0
  have upsum : (∑ g : G, if g∈up then 1 else 0)=up.card := by
    rw [←Finset.sum_filter]
    simp
  refine ⟨Q,?_,fun g => ?_⟩
  · simp only [Q,Finset.sum_add_distrib,upsum,hcard,hbalance]
  · have hlow : q g ≤ Q g := Nat.le_add_right _ _
    have hu : N*Z g < T*(Q g+1) := by
      have hh := Nat.mul_le_mul_left T (Nat.add_le_add_right hlow 1)
      rw [Nat.mul_add,Nat.mul_one] at hh
      have hqr := qr g
      have hrl := rlt g
      omega
    have hl : T*Q g < N*Z g+T := by
      have hqr := qr g
      by_cases h : g∈up
      · have hpos : 0 < r g := (Finset.mem_filter.mp (hup h)).2
        simp only [Q,if_pos h,Nat.mul_add,Nat.mul_one]
        omega
      · simp only [Q,if_neg h,Nat.add_zero]
        omega
    refine ⟨hlow,?_,hu,hl⟩
    apply (Nat.le_div_iff_mul_le ht).mpr
    rw [Nat.mul_comm]
    omega

#print axioms exact_proportional_round103
end RectangularH3.EarlyTransport46
