import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionExactAssembly
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionRestrictedProviderBridge
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionRestrictedLayout

/-! The last exact endpoint. Both inputs below are real, still
unresolved Lean obligations. They must never be declared as axioms.
No official submission is made by this file. -/
namespace ResearchVerification.Friedland.SquareH2.SubmissionEndpoint

theorem exact_of_remaining
    (hLit : ExactAssembly.LiteralInputs)
    (hUnits : RestrictedProviderBridge.UnitObligations) :
    H2AnchorEquivalence.H2Exact :=
  ExactAssembly.exact_of_geometry
    (RestrictedLayout.normalized_of_raw
      (RestrictedProviderBridge.raw_of_units hUnits)) hLit

#print axioms exact_of_remaining
end ResearchVerification.Friedland.SquareH2.SubmissionEndpoint
