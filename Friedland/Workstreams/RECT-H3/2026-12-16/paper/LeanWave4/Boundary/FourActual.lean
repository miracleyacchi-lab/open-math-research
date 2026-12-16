import NodalGeneric
import Mathlib.Tactic.LinearCombination

/-! The four-group rank-one pair model. Every displayed vanishing law
below follows from named actual pair labels; no abstract general position
of normal planes is used. -/
namespace RectangularH3.Four
open Nodal
noncomputable section

variable {B : Type*} [Fintype B] [DecidableEq B] {n : ℕ}

abbrev Ax (n : ℕ) := Fin 4 ⊕ Fin n
abbrev Bilin (B : Type*) (n : ℕ) := B → Ax n → ℂ
abbrev Off (g : B) := { j : B // j ≠ g }

def unit {K : Type*} [DecidableEq K] (j i : K) : ℂ := if i = j then 1 else 0

def Γ (c : Fin 4) : Ax n := .inl c
def extra (l : Fin n) : Ax n := .inr l

structure Model (B : Type*) [Fintype B] (n : ℕ) where
  grp : B → Fin 4
  rep : Fin 4 → B
  hrep : ∀ c, grp (rep c) = c
  w : Fin 4 → ℂ
  v : B → ℂ
  hvinj : Function.Injective v
  theta : B → ℂ
  htheta : theta (rep 1) ≠ 1
  support : Fin n → Off (rep 0)
  omega : Fin n → B → ℂ
  hsum : ∀ l, ∑ j, omega l j = 0
  hω : ∀ l, omega l (support l).val ≠ 0

namespace Model

variable (M : Model B n)
abbrev g := M.rep 0
abbrev h := M.rep 1
abbrev NonRep := { j : B // j ≠ M.rep (M.grp j) }
abbrev Labels := B ⊕ (Off M.g ⊕ (M.NonRep ⊕ (Unit ⊕ (Fin n × Off M.g))))
abbrev R (F : Bilin B n) (j : B) : ℂ := F j (Γ 0)
abbrev Q (F : Bilin B n) (j : B) : ℂ := F j (Γ 2)

def X : M.Labels → Ax n → ℂ
  | .inl i, a => M.w (M.grp i)*unit (Γ 0) a + M.v i*unit (Γ 2) a + unit (Γ 3) a
  | .inr (.inl j), a => unit (Γ 1) a + M.theta j.val*unit (Γ 0) a
  | .inr (.inr (.inl _)), a => unit (Γ 0) a
  | .inr (.inr (.inr (.inl _))), a => unit (Γ 0) a + unit (Γ 1) a
  | .inr (.inr (.inr (.inr (l,j)))), a => unit (extra l) a +
      (if j = M.support l then M.omega l j.val else 0)*unit (Γ 0) a

def Y : M.Labels → B → ℂ
  | .inl i, j => unit i j
  | .inr (.inl i), j => unit i.val j - unit M.g j
  | .inr (.inr (.inl i)), j => unit i.val j - unit (M.rep (M.grp i.val)) j
  | .inr (.inr (.inr (.inl _))), j =>
      unit M.g j + (1 - M.theta M.h)⁻¹ * (unit M.h j - unit M.g j)
  | .inr (.inr (.inr (.inr (l,i)))), j =>
      if i = M.support l then M.omega l j else unit i.val j - unit M.g j

variable {M}
abbrev MarkAnn (i : B) (F : Bilin B n) : Prop := Ann M.X M.Y (.inl i) F

end Model

open Model
variable {M : Model B n}

theorem marked_vanish {i : B} {F : Bilin B n} (ha : M.MarkAnn i F) (a : Ax n) :
    F i a = 0 := by
  simpa [Y,unit,ite_mul] using ha.2.1 a

theorem radial_R {i : B} {F : Bilin B n} (ha : M.MarkAnn i F) (j : B) :
    R F j = R F (M.rep (M.grp j)) := by
  by_cases hj : j = M.rep (M.grp j)
  · exact congrArg (R F) hj
  have he := ha.1 (.inr (.inr (.inl ⟨j,hj⟩)))
  apply sub_eq_zero.mp
  simpa [X,Y,unit,ite_mul,sub_mul,Finset.sum_sub_distrib] using he

theorem radial_H3 {i : B} {F : Bilin B n} (ha : M.MarkAnn i F) (j : B) :
    F j (Γ 3) = -(M.w (M.grp j)*R F j + M.v j*Q F j) := by
  have he := ha.1 (.inl j)
  have hh : M.w (M.grp j)*R F j + M.v j*Q F j + F j (Γ 3) = 0 := by
    simpa [X,Y,unit,add_mul,ite_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum] using he
  exact eq_neg_of_add_eq_zero_right hh

theorem marked_Q {i : B} {F : Bilin B n} (ha : M.MarkAnn i F) (j : B) (hj : j ≠ i) :
    Q F j = ((M.w (M.grp j)-M.w (M.grp i))/(M.v i-M.v j))*R F j := by
  have he := ha.2.2 j
  have hh : M.w (M.grp i)*R F j + M.v i*Q F j + F j (Γ 3) = 0 := by
    simpa [X,unit,add_mul,ite_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum] using he
  rw [radial_H3 ha] at hh
  have hn : M.v i - M.v j ≠ 0 := sub_ne_zero.mpr (fun h => hj (M.hvinj h).symm)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hn).mpr
  linear_combination hh

theorem radial_H1_diff {i : B} {F : Bilin B n} (ha : M.MarkAnn i F) (j : B) :
    F j (Γ 1) - F M.g (Γ 1) = - M.theta j*(R F j - R F M.g) := by
  by_cases hj : j = M.g
  · simp [hj]
  have he := ha.1 (.inr (.inl ⟨j,hj⟩))
  simp [X,Y,unit,add_mul,sub_mul,ite_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at he
  linear_combination he

theorem radial_H1_anchor {i : B} {F : Bilin B n} (ha : M.MarkAnn i F) :
    F M.g (Γ 1) = - R F M.h := by
  have he := ha.1 (.inr (.inr (.inr (.inl ()))))
  have hh : R F M.g + F M.g (Γ 1) + (1-M.theta M.h)⁻¹ *
      ((R F M.h + F M.h (Γ 1)) - (R F M.g + F M.g (Γ 1))) = 0 := by
    simpa [X,Y,unit,add_mul,sub_mul,ite_mul,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] using he
  have ht : 1-M.theta M.h ≠ 0 := sub_ne_zero.mpr (Ne.symm M.htheta)
  have hh' : (1-M.theta M.h) * (R F M.g + F M.g (Γ 1)) +
      ((R F M.h + F M.h (Γ 1)) - (R F M.g + F M.g (Γ 1))) = 0 := by
    have hm := congrArg ((1-M.theta M.h)*·) hh
    rw [mul_zero,mul_add,← mul_assoc,mul_inv_cancel₀ ht,one_mul] at hm
    exact hm
  have hsum : (1-M.theta M.h)*(F M.g (Γ 1)+R F M.h) = 0 := by
    linear_combination hh' - radial_H1_diff ha M.h
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsum).resolve_left ht)

theorem radial_H1 {i : B} {F : Bilin B n} (ha : M.MarkAnn i F) (j : B) :
    F j (Γ 1) = - R F M.h - M.theta j*(R F j-R F M.g) := by
  have he := radial_H1_diff ha j
  rw [radial_H1_anchor ha] at he
  linear_combination he

theorem marked_R_anchor {i : B} {F : Bilin B n} (ha : M.MarkAnn i F) :
    R F M.h = M.theta i * R F M.g := by
  have he := radial_H1 ha i
  have h0 : R F i = 0 := marked_vanish ha (Γ 0)
  rw [marked_vanish ha (Γ 1),h0] at he
  linear_combination he

end
end RectangularH3.Four
