import FourActual
import Mathlib.Tactic.FinCases

/-! Each extra row reads one marked-label functional, not a shared
projection inferred from a dimension count. -/
namespace RectangularH3.Four
open Nodal Model
noncomputable section

variable {B : Type*} [Fintype B] [DecidableEq B] {n : ℕ}
variable {M : Model B n} {i : B} {F : Bilin B n}

def readω (M : Model B n) (l : Fin n) (F : Bilin B n) : ℂ :=
  ∑ j, M.omega l j * R F j

theorem extra_off (ha : M.MarkAnn i F) (l : Fin n)
    (j : B) (hj : j ≠ (M.support l).val) :
    F j (extra l) = F M.g (extra l) := by
  by_cases h : j = M.g
  · rw [h]
  let t : Off M.g := ⟨j,h⟩
  have ht : t ≠ M.support l := fun e => hj (congrArg Subtype.val e)
  have he := ha.1 (.inr (.inr (.inr (.inr (l,t)))))
  apply sub_eq_zero.mp
  simpa [X,Y,unit,ht,t,ite_mul,sub_mul,Finset.sum_sub_distrib] using he

theorem extra_radial (ha : M.MarkAnn i F) (l : Fin n) (j : B) :
    F j (extra l) = F M.g (extra l) -
      if j = (M.support l).val then readω M l F else 0 := by
  let p : B := (M.support l).val
  have he := ha.1 (.inr (.inr (.inr (.inr (l,M.support l)))))
  have hh : ∑ k, M.omega l k * (F k (extra l) + M.omega l p*R F k) = 0 := by
    simpa [X,Y,unit,p,add_mul,Finset.sum_add_distrib,ite_mul,mul_assoc,← Finset.mul_sum] using he
  have hx (k : B) : F k (extra l) =
      F M.g (extra l) + (if k = p then F p (extra l) - F M.g (extra l) else 0) := by
    by_cases hk : k = p
    · simp [hk]
    · simp only [if_neg hk, add_zero]
      exact extra_off ha l k hk
  have hs : (∑ k, M.omega l k * F k (extra l)) =
      M.omega l p * (F p (extra l)-F M.g (extra l)) := by
    calc
      _ = ∑ k, (M.omega l k * F M.g (extra l) +
          if k = p then M.omega l k * (F p (extra l)-F M.g (extra l)) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [hx k,mul_add,mul_ite,mul_zero]
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_mul,M.hsum,zero_mul,zero_add]
        simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hg : M.omega l p * (F p (extra l) - F M.g (extra l) + readω M l F) = 0 := by
    unfold readω
    rw [mul_add,← hs,Finset.mul_sum,← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl (fun _ _ => by ring)).trans hh
  have hp : F p (extra l) - F M.g (extra l) + readω M l F = 0 :=
    (mul_eq_zero.mp hg).resolve_left (M.hω l)
  by_cases hj : j = p
  · rw [hj,if_pos rfl]
    linear_combination hp
  · simpa only [if_neg (show j ≠ (M.support l).val from hj),sub_zero] using extra_off ha l j hj

theorem extra_mark (ha : M.MarkAnn i F) (l : Fin n) :
    F M.g (extra l) = if i = (M.support l).val then readω M l F else 0 := by
  have he := extra_radial ha l i
  rw [marked_vanish ha] at he
  linear_combination -he

theorem ext_zero (ha : M.MarkAnn i F)
    (hR : ∀ j, R F j = 0) (hQ : ∀ j, Q F j = 0) : F = 0 := by
  funext j a
  change F j a = 0
  rcases a with k|l
  · fin_cases k
    · exact hR j
    · change F j (Γ 1) = 0
      rw [radial_H1 ha,hR,hR,hR,neg_zero,sub_zero,mul_zero,sub_zero]
    · exact hQ j
    · change F j (Γ 3) = 0
      rw [radial_H3 ha,hR,hQ,mul_zero,mul_zero,add_zero,neg_zero]
  · have hx (l : Fin n) : readω M l F = 0 := by simp [readω,hR]
    rw [show Sum.inr l = extra l from rfl,extra_radial ha,extra_mark ha,hx,ite_self,ite_self,sub_self]

end
end RectangularH3.Four
