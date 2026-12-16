import SubmissionWave7
import KnownShortWave7
import KnownFiniteWave7

namespace RectangularH3.SubmissionWave7

/-- All finite and short certificates used to narrow the residual are supplied.
The remaining three geometric routes are still explicit obligations. -/
theorem exact_iff_remaining_checked : H3Exact ↔ Remaining :=
  exact_iff_remaining finite_verified short_verified

theorem exact_iff_routes_checked : H3Exact ↔ RequiredRoutes :=
  exact_iff_routes finite_verified short_verified

#print axioms exact_iff_remaining_checked
#print axioms exact_iff_routes_checked
end RectangularH3.SubmissionWave7
