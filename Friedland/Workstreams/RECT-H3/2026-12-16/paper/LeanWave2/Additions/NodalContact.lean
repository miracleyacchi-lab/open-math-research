import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# The codimension-one residual: an explicit nodal configuration

Put a = n+3, b = m+1. The (n+2)m product labels are (i,j).
In the first factor use the coefficients of (X-j)X^i, except at i=1
where the vector is the coefficient list of (X-j)(X-ρ(j)). The second
factor is e_{j+1}−i e₀. Here ρ is the cyclic successor on m≥3 columns.

For a form singular at (i,j) and vanishing at all labels, the zeroth
column is proportional to evaluation at j. At i=1 it must in fact vanish;
the remaining form is supported only at column ρ(j)+1. At i=0, if the
zeroth column vanishes, the whole form is zero.
-/

namespace RectangularH3.Nodal
noncomputable section

abbrev Lab (n m : ℕ) := Fin (n+2) × Fin m
abbrev Form (n m : ℕ) := Fin (m+1) → Fin (n+3) → ℂ
abbrev Mark (n m : ℕ) := Fin (n+3) ⊕ Fin m

variable {n m : ℕ}

def node {k : ℕ} (j : Fin k) : ℂ := (j.val : ℂ)

theorem node_inj {k : ℕ} : Function.Injective (node (k := k)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

theorem node_ne {k : ℕ} {i j : Fin k} (h : i ≠ j) : node i - node j ≠ 0 :=
  sub_ne_zero.mpr (fun e => h (node_inj e))

def delta (u : Fin (n+3) → ℂ) (i : Fin (n+2)) (j : Fin m) : ℂ :=
  u i.succ - node j * u i.castSucc

def diff (u : Fin (n+3) → ℂ) (i : Fin (n+2)) (j : Fin m) : ℂ :=
  delta u i j - if i = 1 then node (finRotate m j) * delta u 0 j else 0

structure Singular (F : Form n m) (p : Lab n m) : Prop where
  radial : ∀ i j, diff (F j.succ) i j = node i * diff (F 0) i j
  first : ∀ k, F p.2.succ k = node p.1 * F 0 k
  second : ∀ k, diff (F k) p.1 p.2 = 0

theorem zero_ne_one_idx : (0 : Fin (n+2)) ≠ 1 := by simp

theorem diff_zero (u : Fin (n+3) → ℂ) (j : Fin m) :
    diff u 0 j = u 1 - node j * u 0 := by
  rw [diff,if_neg zero_ne_one_idx,sub_zero]
  rfl

theorem diff_one (u : Fin (n+3) → ℂ) (j : Fin m) :
    diff u 1 j = u 2 - node j * u 1 - node (finRotate m j) * (u 1 - node j * u 0) := by
  rw [diff,if_pos rfl]
  rfl

theorem diff_scale (u v : Fin (n+3) → ℂ) (i : Fin (n+2)) (j : Fin m)
    (α : ℂ) (h : ∀ k, u k = α * v k) : diff u i j = α * diff v i j := by
  unfold diff delta
  simp only [h]
  split <;> ring

theorem diff_vanish (u : Fin (n+3) → ℂ) (j : Fin m)
    (h : ∀ i, diff u i j = 0) (k : Fin (n+3)) :
    u k = u 0 * node j ^ k.val := by
  have hz : delta u 0 j = 0 := by
    simpa only [diff,if_neg zero_ne_one_idx,sub_zero] using h 0
  have hc (i : Fin (n+2)) : u i.succ = node j * u i.castSucc := by
    have hh := h i
    rw [diff,hz,mul_zero,ite_self,sub_zero] at hh
    exact sub_eq_zero.mp hh
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [hc i,ih,Fin.val_succ,Fin.val_castSucc,pow_succ]
    ring

theorem Singular.base {F : Form n m} {p : Lab n m} (h : Singular F p) (k : Fin (n+3)) :
    F 0 k = F 0 0 * node p.2 ^ k.val := by
  apply diff_vanish _ _
  intro i
  by_cases hi : i = p.1
  · subst i; exact h.second 0
  have he := (h.radial i p.2).symm.trans (diff_scale _ _ _ _ _ h.first)
  exact (mul_eq_zero.mp (show (node i-node p.1)*diff (F 0) i p.2 = 0 by
    rw [sub_mul,he,sub_self])).resolve_left (node_ne hi)

theorem Singular.cols {F : Form n m} {p : Lab n m} (h : Singular F p)
    (hz : F 0 0 = 0) (j : Fin m) (k : Fin (n+3)) :
    F j.succ k = F j.succ 0 * node j ^ k.val := by
  apply diff_vanish _ _
  intro i
  rw [h.radial]
  have hb (t) : F 0 t = 0 := by rw [h.base t,hz,zero_mul]
  simp only [diff,delta,hb,mul_zero,sub_zero,ite_self]

theorem rotate_ne (hm : 3 ≤ m) (j : Fin m) :
    j ≠ finRotate m j ∧ j ≠ finRotate m (finRotate m j) := by
  have : NeZero m := ⟨by omega⟩
  rw [finRotate_apply,finRotate_apply]
  have h1 : (0 : Fin m) ≠ 1 := by
    intro h; have ht := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)] at ht
  have h2 : (0 : Fin m) ≠ 1 + 1 := by
    intro h; have ht := congrArg Fin.val h
    simp [Fin.val_add,Nat.mod_eq_of_lt (show 1 < m by omega),Nat.mod_eq_of_lt (show 2 < m by omega)] at ht
  constructor
  · intro h
    exact h1 (add_left_cancel ((add_zero _).trans h))
  · intro h
    rw [add_assoc] at h
    exact h2 (add_left_cancel ((add_zero _).trans h))

theorem diff_shift (u : Fin (n+3) → ℂ) (j : Fin m) :
    diff u 1 j = diff u 1 (finRotate m j) +
    (node (finRotate m (finRotate m j)) - node j) * diff u 0 (finRotate m j) := by
  rw [diff_one,diff_one,diff_zero]
  ring

theorem second_base {F : Form n m} {j : Fin m} (hm : 3 ≤ m)
    (h : Singular F (1,j)) : F 0 0 = 0 := by
  let k := finRotate m j
  have he := h.second k.succ
  change diff (F k.succ) 1 j = 0 at he
  rw [diff_shift, h.radial, h.radial] at he
  have hn0 : node (0 : Fin (n+2)) = 0 := by simp [node]
  have hn1 : node (1 : Fin (n+2)) = 1 := by simp [node]
  rw [hn0,hn1,zero_mul,mul_zero,add_zero,one_mul] at he
  rw [diff_one] at he
  have h1 : F 0 1 = F 0 0 * node j := by
    simpa using h.base 1
  have h2 : F 0 2 = F 0 0 * node j ^ 2 := by
    simpa [Fin.val_ofNat, Nat.mod_eq_of_lt (show 2 < n+3 by omega)] using h.base 2
  rw [h1,h2] at he
  have hp : F 0 0 * ((node j-node k)*(node j-node (finRotate m k))) = 0 := by
    refine Eq.trans ?_ he
    unfold k
    ring
  exact (mul_eq_zero.mp hp).resolve_right
    (mul_ne_zero (node_ne (rotate_ne hm j).1) (node_ne (rotate_ne hm j).2))

theorem first_zero {F : Form n m} {j : Fin m}
    (h : Singular F (0,j)) (hz : F 0 0 = 0) : F = 0 := by
  funext k i
  change F k i = 0
  cases k using Fin.cases with
  | zero => rw [h.base,hz,zero_mul]
  | succ k =>
    by_cases hk : k = j
    · subst k; rw [h.first i,h.base,hz,zero_mul,mul_zero]
    have he := h.second k.succ
    change diff (F k.succ) 0 j = 0 at he
    rw [diff_zero,h.cols hz k 1,Fin.val_one,pow_one] at he
    have hp : F k.succ 0 * (node k - node j) = 0 := by
      rw [mul_sub,mul_comm (F k.succ 0) (node j)]
      exact he
    rw [h.cols hz, (mul_eq_zero.mp hp).resolve_right (node_ne hk), zero_mul]

theorem second_zero {F : Form n m} {j k : Fin m} (hm : 3 ≤ m)
    (h : Singular F (1,j)) (hk : k ≠ finRotate m j) (i : Fin (n+3)) :
    F k.succ i = 0 := by
  have hz := second_base hm h
  by_cases hj : k = j
  · subst k; rw [h.first i,h.base,hz,zero_mul,mul_zero]
  have he := h.second k.succ
  change diff (F k.succ) 1 j = 0 at he
  rw [diff_one,h.cols hz k 1,h.cols hz k 2] at he
  have cv : (2 : Fin (n+3)).val = 2 :=
    Nat.mod_eq_of_lt (show 2 < n+3 by omega)
  rw [cv,Fin.val_one,pow_one] at he
  have hp : F k.succ 0 * ((node k-node j)*(node k-node (finRotate m j))) = 0 := by
    refine Eq.trans ?_ he
    ring
  rw [h.cols hz, (mul_eq_zero.mp hp).resolve_right
    (mul_ne_zero (node_ne hj) (node_ne hk)),zero_mul]

end
end RectangularH3.Nodal
