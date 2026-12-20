import HigherFiniteIntervalChecker
import Lean.Elab.Tactic.Omega

namespace RectangularH3.LowDeficit
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

private theorem accept13  : ∀ (a : Fin 13) (e : Fin 65),
    higherFiniteAccept higher65Hints (a.val+13) 65 (e.val+131) = true := by
  decide +kernel

private theorem accept26  : ∀ (a : Fin 13) (e : Fin 65),
    higherFiniteAccept higher65Hints (a.val+26) 65 (e.val+131) = true := by
  decide +kernel

private theorem accept39  : ∀ (a : Fin 13) (e : Fin 65),
    higherFiniteAccept higher65Hints (a.val+39) 65 (e.val+131) = true := by
  decide +kernel

private theorem accept52  : ∀ (a : Fin 14) (e : Fin 65),
    higherFiniteAccept higher65Hints (a.val+52) 65 (e.val+131) = true := by
  decide +kernel

/-- All b=65 active formats. The already checked first slice is imported,
and no separate witness is recorded for any of the 3,651 floor intervals. -/
theorem higher_65_accept_all_active (a E : ℕ)
    (ha₁ : 9≤a) (ha₂ : a≤65) (he₁ : 131≤E) (he₂ : E≤195) :
    higherFiniteAccept higher65Hints a 65 E = true := by
  let e : Fin 65 := ⟨E-131,by omega⟩
  have he : e.val+131=E := by change E-131+131=E; omega
  by_cases h12 : a≤12
  · let i : Fin 4 := ⟨a-9,by omega⟩
    have h : i.val+9=a := by change a-9+9=a; omega
    simpa only [h,he] using higher_65_accept_9_12 i e
  by_cases h25 : a≤25
  · let i : Fin 13 := ⟨a-13,by omega⟩
    have h : i.val+13=a := by change a-13+13=a; omega
    simpa only [h,he] using accept13 i e
  by_cases h38 : a≤38
  · let i : Fin 13 := ⟨a-26,by omega⟩
    have h : i.val+26=a := by change a-26+26=a; omega
    simpa only [h,he] using accept26 i e
  by_cases h51 : a≤51
  · let i : Fin 13 := ⟨a-39,by omega⟩
    have h : i.val+39=a := by change a-39+39=a; omega
    simpa only [h,he] using accept39 i e
  · let i : Fin 14 := ⟨a-52,by omega⟩
    have h : i.val+52=a := by change a-52+52=a; omega
    simpa only [h,he] using accept52 i e

#print axioms higher_65_accept_all_active
end RectangularH3.LowDeficit
