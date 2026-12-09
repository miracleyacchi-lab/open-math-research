import Mathlib

/-!
Uncompiled auxiliary lemmas for the local event-band proof.
Not part of the official submission; no claim of kernel verification.
The arithmetic hypotheses are supplied by the mathematical path proof.
-/

namespace Erdos1052Research.EventBand

theorem special_path_gap {p s r B M V : ℕ}
    (hsp : s ≤ p) (hpr : p ≤ r)
    (hsmall : s ≤ B → r ≤ V)
    (hgap : ¬ (B < s ∧ s ≤ M)) :
    p ≤ V ∨ M < p := by
  by_cases h : s ≤ B
  · exact Or.inl (hpr.trans (hsmall h))
  · exact Or.inr (by omega)

theorem simple_path_gap {p s r d D C M U V : ℕ}
    (hsp : s ≤ p) (hpr : p ≤ r)
    (hsmall : d ≤ D → r ≤ V)
    (horder : 2*d+1 ≤ r)
    (hreturn : s ≤ M → r ≤ U)
    (hcut : U ≤ 2*(C+1))
    (hgap : ¬ (D < d ∧ d ≤ C)) :
    p ≤ V ∨ M < p := by
  by_cases hd : d ≤ D
  · exact Or.inl (hpr.trans (hsmall hd))
  · have hc : C < d := by omega
    have hs : M < s := by
      by_contra! hh
      have hr := hreturn hh
      omega
    exact Or.inr (by omega)

end Erdos1052Research.EventBand
