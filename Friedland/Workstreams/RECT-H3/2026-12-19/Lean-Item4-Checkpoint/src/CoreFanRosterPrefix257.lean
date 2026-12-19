import CoreFanPrefixGuard256
import CoreFanRosterOrdered246

/-! Guard the first h planes' simultaneous spanning on the very same
raw factors used for each ordered rank certificate. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section
variable {A C : ℕ} {r : Fin 6} {e : FanVertex230 × FanVertex230}

def fanHead257 (r : Fin 6) : Fin (fanHeight230 r) ↪ Fin (fanFirst230 r) :=
  Fin.castLEEmb ((show ∀ r : Fin 6, fanHeight230 r ≤ fanFirst230 r from by decide +kernel) r)

theorem fan_roster_prefix257
    (he : e ∈ fanEdges230 (fanVertices230 r))
    (seed : ∀ u ∈ fanVertices230 r, ∀ hu : fanDim230 r u ≤ fanFirst230 r*u.1,
      Contact.Generic (fun z : CoreMarkIndex226 (fanFirst230 r*u.1-fanDim230 r u)
          (fanFirst230 r) u.1 → ℂ =>
        Function.Surjective (fanFramePrefix256 ((coreMarkFrame226
          (fanCanonicalPivot234 _ _ _ hu)).map (eval z)) (fanHead257 r)).mulVec)) :
    Contact.Generic (fun w : ((g : FanGroup231 A C) × fanRaw234 r e g) → ℂ =>
      Function.Surjective (fanGlobalPrefix255 (fanRosterGeometry234 he w) (fanHead257 r)).mulVec) := by
  let P (g : FanGroup231 A C) (z : fanRaw234 r e g → ℂ) :=
    Function.Surjective (fanFramePrefix256 ((coreMarkFrame226
      (fanCanonicalPivot234 _ _ _
        (fan_cert_vertex_data230 _ _ (fan_group_vertex_mem234 he g)).2)).map (eval z))
      (fanHead257 r)).mulVec
  have hP (g : FanGroup231 A C) : Contact.Generic (P g) :=
    seed _ (fan_group_vertex_mem234 he g) _
  have hg := Contact.generic_forall (fun g : FanGroup231 A C =>
    generic_injective_pull149
      (show fanRaw234 r e g ↪ ((h : FanGroup231 A C) × fanRaw234 r e h) from
        ⟨Sigma.mk g,by intro u v hu; injection hu⟩) (P g) (hP g))
  apply hg.mono
  intro w hw
  apply fan_prefix_dispatch255
  intro g
  exact hw g

#print axioms fan_roster_prefix257
end
end RectangularH3.FortyEight.SmallWide
