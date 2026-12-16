import BinMoment28
import BinWidths28
import Mathlib.Algebra.Ring.GeomSum

/-! Completed divided differences and the two direct polynomial blocks. -/
namespace RectangularH3.Four.Bins
noncomputable section
open scoped BigOperators
variable {m k l : ℕ} (t : Fin m → ℂ) (hi : Function.Injective t)

def diff (u : ℕ) (x y : ℂ) : ℂ := ∑ r ∈ Finset.range u, x^r * y^(u-1-r)

theorem diff_eq (u : ℕ) (x y : ℂ) (h : x≠y) : diff u x y=(x^u-y^u)/(x-y) :=
  (eq_div_iff (sub_ne_zero.mpr h)).mpr (geom_sum₂_mul x y u)

def pulse (u : ℕ) (a s : Fin m) (x : ℂ) : ℂ :=
  if s.val≤a.val ∧ a.val<s.val+u then x^(u-1-(a.val-s.val)) else 0

include hi in
theorem completed (u : ℕ) (a s : Fin m) (x : ℂ) (ha : u≤a.val+1) :
    ∑ i, row t a i * diff u (t i) x * col t i s = pulse u a s x := by
  simp only [diff,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (r) (hr : r∈Finset.range u) :
      ∑ i, row t a i * (t i ^ r * x ^ (u-1-r)) * col t i s =
        (if s.val+r=a.val then 1 else 0) * x ^ (u-1-r) := by
    rw [←moment t hi a s r (by have := Finset.mem_range.mp hr;omega),Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [Finset.sum_congr rfl he]
  by_cases h : s.val≤a.val ∧ a.val<s.val+u
  · rw [Finset.sum_eq_single (a.val-s.val)]
    · rw [if_pos (by omega),one_mul,pulse,if_pos h]
    · intro r _ hr
      rw [if_neg (by omega),zero_mul]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  · rw [pulse,if_neg h]
    apply Finset.sum_eq_zero
    intro r hr
    rw [if_neg (by have := Finset.mem_range.mp hr;omega),zero_mul]

include hi in
theorem transfer (u : ℕ) (a : Fin m) (x : ℂ) (ha : u≤a.val+1) (P : Fin m → ℂ) :
    ∑ i, row t a i * diff u (t i) x * (∑ s, col t i s * P s) =
      ∑ s, pulse u a s x * P s := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [←completed t hi u a s x ha,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

variable [NeZero m]

def seed (l j : ℕ) (p : Fin k) (s : Fin m) : ℂ :=
  ∑ r : Fin (width k l m j), direct t r.val s * coeff j p r

include hi in
theorem seed_support {j : ℕ} (p : Fin k) (s : Fin m) (hs : width k l m j≤s.val) :
    seed t l j p s=0 := by
  unfold seed
  apply Finset.sum_eq_zero
  intro r _
  have hl := lt_of_lt_of_le r.isLt hs
  rw [direct_tri t hi _ _ hl.le,if_neg hl.ne,zero_mul]

include hi in
theorem seed_eval (l j : ℕ) (p : Fin k) (i : Fin m) :
    ∑ s, col t i s * seed t l j p s =
      col t i 0 * (hit m l j p * t i ^ degree m l j p) := by
  simp only [seed,Finset.mul_sum]
  rw [Finset.sum_comm,←coefficient_eval (NeZero.pos m),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [←mul_assoc,←Finset.sum_mul,direct,recover t hi]
  ring

#print axioms completed
#print axioms transfer
#print axioms seed_support
#print axioms seed_eval
end
end RectangularH3.Four.Bins
