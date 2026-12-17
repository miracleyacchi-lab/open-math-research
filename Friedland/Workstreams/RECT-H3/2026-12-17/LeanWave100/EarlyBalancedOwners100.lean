import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Ring

/-! THIRD_GAP §3 balanced floor owners. All counts use the same cyclic
word of physical owner sizes, including its wraparound pair. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

def balancedOwner100 (a R : Nat) (i : Fin a) : Nat :=
  ((i.val+1)*R)/a - (i.val*R)/a

def thirdDegree100 (a b R : Nat) (i : Fin a) : Nat :=
  balancedOwner100 a R i + balancedOwner100 a R (finRotate a i) - b

def thirdClassCount100 (a b R j : Nat) : Nat :=
  Fintype.card {i : Fin a // thirdDegree100 a b R i = j}

theorem floor_increment100 {a : Nat} (ha : 0 < a) (x y : Nat) :
    y/a ≤ (x+y)/a-x/a ∧ (x+y)/a-x/a ≤ y/a+1 := by
  have hx : x = a*(x/a)+x%a := by
    rw [Nat.add_comm,Nat.mod_add_div]
  have hy : y = a*(y/a)+y%a := by
    rw [Nat.add_comm,Nat.mod_add_div]
  have hh : (x+y)/a = x/a+y/a+(x%a+y%a)/a := by
    calc
      _ = (a*(x/a+y/a)+(x%a+y%a))/a := by
        congr 1
        conv_lhs => rw (occs := [1]) [hx]
        conv_lhs => rw (occs := [1]) [hy]
        ring
      _ = _ := Nat.mul_add_div ha _ _
  have hrx := Nat.mod_lt x ha
  have hry := Nat.mod_lt y ha
  have hh' : (x%a+y%a)/a < 2 := (Nat.div_lt_iff_lt_mul ha).2 (by omega)
  rw [hh,Nat.add_assoc,Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (Nat.lt_succ_iff.mp hh') _⟩

theorem balanced_owner_total100 {a R : Nat} (ha : 0 < a) :
    (∑ i : Fin a, balancedOwner100 a R i) = R := by
  unfold balancedOwner100
  rw [Fin.sum_univ_eq_sum_range (fun i : Nat => (i+1)*R/a-i*R/a) a]
  rw [Finset.sum_range_tsub (f:=fun i => i*R/a)
    (fun i j h => Nat.div_le_div_right (Nat.mul_le_mul_right R h)) a]
  simp only [Nat.zero_mul,Nat.zero_div,Nat.sub_zero]
  rw [Nat.mul_comm,Nat.mul_div_cancel _ ha]

theorem balanced_owner_bounds100 {a R : Nat} (ha : 0 < a) (i : Fin a) :
    R/a ≤ balancedOwner100 a R i ∧ balancedOwner100 a R i ≤ R/a+1 := by
  simpa only [balancedOwner100,Nat.add_mul,Nat.one_mul] using floor_increment100 ha (i.val*R) R

theorem balanced_owner_pair_expr100 {a R : Nat} (ha : 0 < a) (i : Fin a) :
    balancedOwner100 a R i + balancedOwner100 a R (finRotate a i) =
      ((i.val+2)*R)/a - (i.val*R)/a := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  by_cases h : i = Fin.last a
  · subst i
    have hshift : ((a+2)*R)/(a+1) = R + R/(a+1) := by
      have h₀ : (a+2)*R = (a+1)*R+R := by ring
      rw [h₀,Nat.mul_add_div ha]
    have htop : ((a+1)*R)/(a+1) = R := by
      rw [Nat.mul_comm,Nat.mul_div_cancel _ ha]
    have hle : a*R/(a+1) ≤ R :=
      (Nat.div_le_div_right (Nat.mul_le_mul_right R (Nat.le_succ _))).trans_eq htop
    simp only [balancedOwner100,finRotate_last,Fin.val_last,Fin.val_zero,Nat.zero_mul,Nat.zero_div,
      Nat.sub_zero,Nat.zero_add,Nat.one_mul,htop,hshift]
    change (R-a*R/(a+1))+R/(a+1) = R+R/(a+1)-a*R/(a+1)
    exact (Nat.sub_add_comm hle).symm
  · have hrot := coe_finRotate_of_ne_last h
    have h1 : i.val*R/(a+1) ≤ (i.val+1)*R/(a+1) :=
      Nat.div_le_div_right (Nat.mul_le_mul_right R (Nat.le_succ _))
    have h2 : (i.val+1)*R/(a+1) ≤ (i.val+2)*R/(a+1) :=
      Nat.div_le_div_right (Nat.mul_le_mul_right R (Nat.le_succ _))
    unfold balancedOwner100
    rw [hrot]
    change ((i.val+1)*R/(a+1) - i.val*R/(a+1)) +
      ((i.val+2)*R/(a+1) - (i.val+1)*R/(a+1)) =
        (i.val+2)*R/(a+1)-i.val*R/(a+1)
    rw [Nat.add_comm]; exact Nat.sub_add_sub_cancel h2 h1

theorem balanced_owner_pair_bounds100 {a R : Nat} (ha : 0 < a) (i : Fin a) :
    (2*R)/a ≤ balancedOwner100 a R i + balancedOwner100 a R (finRotate a i) ∧
      balancedOwner100 a R i + balancedOwner100 a R (finRotate a i) ≤ (2*R)/a+1 := by
  rw [balanced_owner_pair_expr100 ha]
  simpa only [Nat.add_mul] using floor_increment100 ha (i.val*R) (2*R)

theorem third_rank_scaled_window100 {a b R : Nat} (ha : 0 < a)
    (lo : a*(7*b+9) ≤ 7*(2*R)) (hi : 2*(2*R) < a*(2*b+3)) :
    a*(b+1) ≤ 2*R ∧ 2*R < a*(b+2) ∧ a*(2*b+3) ≤ 4*R+a := by
  rw [Nat.mul_add,Nat.mul_left_comm a 7] at lo
  rw [Nat.mul_add,Nat.mul_left_comm a 2] at hi
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm a 2] at *
  have h0 : a*9 = 9*a := Nat.mul_comm _ _
  have h1 : a*2 = 2*a := Nat.mul_comm _ _
  have h2 : a*3 = 3*a := Nat.mul_comm _ _
  omega

theorem third_degree_two_classes100 {a b R : Nat} (ha : 0 < a)
    (lo : a*(7*b+9) ≤ 7*(2*R)) (hi : 2*(2*R) < a*(2*b+3)) :
    ∀ i, thirdDegree100 a b R i = 1 ∨ thirdDegree100 a b R i = 2 := by
  obtain ⟨h₀,h₁,_⟩ := third_rank_scaled_window100 ha lo hi
  have hq₀ : b+1 ≤ (2*R)/a := (Nat.le_div_iff_mul_le ha).2 (by rwa [Nat.mul_comm])
  have hq₁ : (2*R)/a < b+2 := (Nat.div_lt_iff_lt_mul ha).2 (by rw [Nat.mul_comm (b+2) a]; exact h₁)
  intro i
  have h := balanced_owner_pair_bounds100 ha (R:=R) i
  unfold thirdDegree100
  omega

theorem third_owner_divisor_parity100 {a b R : Nat} (ha : 0 < a)
    (lo : a*(7*b+9) ≤ 7*(2*R)) (hi : 2*(2*R) < a*(2*b+3))
    (m : Nat) :
    (b=2*m → R/a=m) ∧ (b=2*m+1 → R/a=m+1) := by
  obtain ⟨hl,hu,_⟩ := third_rank_scaled_window100 ha lo hi
  constructor
  · intro he
    subst b
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm a 2] at hl hu
    have hL : m ≤ R/a := (Nat.le_div_iff_mul_le ha).2 (by
      rw [Nat.mul_comm]; omega)
    have hU : R/a < m+1 := (Nat.div_lt_iff_lt_mul ha).2 (by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm m a]
      have ha2 : a*2=2*a := Nat.mul_comm _ _
      omega)
    omega
  · intro ho
    subst b
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm a 2] at hl hu
    have hL : m+1 ≤ R/a := (Nat.le_div_iff_mul_le ha).2 (by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm m a]
      omega)
    have hU : R/a < m+2 := (Nat.div_lt_iff_lt_mul ha).2 (by
      rw [Nat.add_mul,Nat.mul_comm m a]
      have ha2 : a*2=2*a := Nat.mul_comm _ _
      have ha3 : a*3=3*a := Nat.mul_comm _ _
      omega)
    omega

#print axioms balanced_owner_pair_bounds100
#print axioms third_degree_two_classes100
#print axioms third_owner_divisor_parity100
end RectangularH3.EarlyTransport46
