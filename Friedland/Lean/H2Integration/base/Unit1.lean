import Sparse

namespace ResearchVerification.Friedland.SquareH2.AllJetUnits

open Matrix RestrictedDirectJet SparseJetUnits

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit1 : IsUnit ((directMinor data1 sel1).map (Int.castRingHom ℂ)) := by
  apply SparseReplay1009.complex_unit _ sparseTrace1
  decide +kernel

end ResearchVerification.Friedland.SquareH2.AllJetUnits
