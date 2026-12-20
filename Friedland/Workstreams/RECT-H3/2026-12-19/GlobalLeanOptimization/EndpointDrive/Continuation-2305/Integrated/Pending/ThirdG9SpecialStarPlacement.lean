import ThirdG9LiteralStarBudget
import Mathlib.Logic.Equiv.Fin.Basic

namespace RectangularH3.ThirdG9
/-- Read the two integer multiplicities as distinct original groups.
A star index in Fin (t−1) stands for the actual weight index+1 in the
ordered leading-star list, so this consumes at most one star per group. -/
theorem special_source_star_placement {t L q v : ℕ} (ht : 6≤t)
    (hL : 4*t≤L) (hq : 1≤q) (hqt : q≤t-2) (hv : (L-t+1)/2≤v) :
    ∃ (lo hi : ℕ) (_ : (Fin lo ⊕ Fin hi) ↪ Fin v)
      (u U : Fin (t-1)),
      3 ≤ u.val+1 ∧ U.val=u.val+1 ∧ lo+hi<v ∧
      lo*(u.val+1)+hi*(U.val+1)=(q*(L-2*t+q+1)+1)/2 := by
  let w := max 3 q
  let h := (q*(L-2*t+q+1)+1)/2
  let m := h/w
  let r := h%w
  have hb := special_source_star_budget ht hL hq hqt hv
  change 3≤w ∧ w+1≤t-1 ∧ r≤m ∧ m<v ∧ (m-r)*w+r*(w+1)=h at hb
  obtain ⟨hw,hw',hr,hm,he⟩ := hb
  let lo := m-r
  have htotal : lo+r = m := by dsimp [lo]; omega
  let send : (Fin lo ⊕ Fin r) ↪ Fin v :=
    finSumFinEquiv.toEmbedding.trans (Fin.castLEEmb (by omega : lo+r≤v))
  refine ⟨lo,r,send,⟨w-1,by omega⟩,⟨w,by omega⟩, ?_⟩
  change 3≤w-1+1 ∧ w=w-1+1 ∧ lo+r<v ∧ lo*(w-1+1)+r*(w+1)=h
  have h₁ : w-1+1=w := by omega
  rw [h₁]
  exact ⟨hw,rfl,by omega,he⟩

#print axioms special_source_star_placement
end RectangularH3.ThirdG9
