import Mathlib

/- Elementary carry algebra only. Uncompiled draft, outside active root. -/
namespace OddAxisClosureDraft

theorem carry_step (d v k L S S' c c' : ℤ)
    (h : d*v-k*L+S = S'+c-c') (hc : c ≤ c') :
    d*v-k*L+S ≤ S' := by
  linarith

theorem terminal_step (d v k L S c sigma : ℤ)
    (h : d*v-k*L+S = c-sigma) (hc : c ≤ sigma) :
    d*v-k*L+S ≤ 0 := by
  linarith

end OddAxisClosureDraft
