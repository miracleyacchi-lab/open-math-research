import CoreFanTerminalFlag468

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

/-- On the same generic Gram open the terminal test does not depend
on which original labels constitute an initial segment. -/
theorem actual_terminal_symmetry475 {a b c r k : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (e : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=r) e≠0)
    (t : Fin k ↪ Fin r) (hb : 1≤b) (hk : k≤a) (hCount : a*b≤r+k*(b-1)) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      ∀ U : Finset (Fin r), U.card=k →
        actualCoefficient460 Sum.inl (fanRawWord307 e) x U=⊥) := by
  classical
  let inc : Arm293 a b c r ↪ Arm293 a b c r ⊕ J := ⟨Sum.inl, Sum.inl_injective⟩
  apply ((raw_coefficient_symmetric460 e hD).and
    (actual_terminal_flag468 inc (fanRawWord307 e) t hb hk hCount)).mono
  intro x hx U hU
  have hcard : (Finset.univ.map t).card=k := by simp
  have hh := hx.1 U (Finset.univ.map t) (hU.trans hcard.symm)
  change finrank ℂ (actualCoefficient460 Sum.inl (fanRawWord307 e) x U) =
    finrank ℂ (actualCoefficient460 Sum.inl (fanRawWord307 e) x (Finset.univ.map t)) at hh
  have ht : actualCoefficient460 Sum.inl (fanRawWord307 e) x (Finset.univ.map t)=⊥ := hx.2
  rw [ht,finrank_bot] at hh
  exact (Submodule.finrank_eq_zero.mp hh)

#print axioms actual_terminal_symmetry475
end
end RectangularH3.FortyEight.SmallWide
