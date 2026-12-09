import Mathlib

/- Uncompiled local interface draft. Not imported by the active verification root.
   No assertion about generic transversality is made. -/
namespace FriedlandPathDraft

theorem budget (a m r v L : ℤ) (hv : v + r = m * m)
    (hr : a * (m * m) ≤ r * (a + L)) : a * v ≤ r * L := by
  rw [← hv] at hr
  nlinarith

theorem interface_sufficient {K U W Z : Type*}
    [AddCommGroup K] [AddCommGroup U] [AddCommGroup W] [AddCommGroup Z]
    (l : K →+ W) (r : K →+ Z) (u : U →+ W)
    (hu : Function.Injective u)
    (hlr : ∀ k, l k = 0 → r k = 0 → k = 0)
    (hsep : ∀ q k, u q + l k = 0 → r k = 0 → l k = 0) :
    ∀ q k, u q + l k = 0 → r k = 0 → q = 0 ∧ k = 0 := by
  intro q k h hR
  have hL := hsep q k h hR
  have hk := hlr k hL hR
  have hU : u q = 0 := by simpa [hL] using h
  have hq : q = 0 := hu (by simpa using hU)
  exact ⟨hq, hk⟩

end FriedlandPathDraft
