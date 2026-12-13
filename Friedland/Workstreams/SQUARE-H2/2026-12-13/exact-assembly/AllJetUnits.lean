import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionSparseJetUnits
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionRestrictedProviderBridge

/-! Exact source proofs for all twelve local unit propositions.
The arithmetic computations MUST succeed in Lean; no unchecked
assertion is inserted. Units 0 and 1 have prior strict receipts.
The other units are staged, not claimed checked. -/
namespace ResearchVerification.Friedland.SquareH2.AllJetUnits

open Matrix RestrictedDirectJet SparseJetUnits

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit0 : IsUnit ((directMinor data0 sel0).map (Int.castRingHom ℂ)) := by
  apply SparseReplay1009.complex_unit _ sparseTrace0
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit1 : IsUnit ((directMinor data1 sel1).map (Int.castRingHom ℂ)) := by
  apply SparseReplay1009.complex_unit _ sparseTrace1
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit2 : IsUnit ((directMinor data2 sel2).map (Int.castRingHom ℂ)) := by
  apply SparseReplay1009.complex_unit _ sparseTrace2
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit3 : IsUnit ((directMinor data3 sel3).map (Int.castRingHom ℂ)) := by
  apply SparseReplay1009.complex_unit _ sparseTrace3
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit4 : IsUnit ((directMinor data4 sel4).map (Int.castRingHom ℂ)) := by
  apply SparseReplay1009.complex_unit _ sparseTrace4
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit5 : IsUnit ((directMinor data5 sel5).map (Int.castRingHom ℂ)) := by
  apply SparseReplay1009.complex_unit _ sparseTrace5
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit6 : IsUnit ((directMinor data6 sel6).map (Int.castRingHom ℂ)) := by
  apply SparseReplay1009.complex_unit _ sparseTrace6
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit7 : IsUnit ((directMinor data7 sel7).map (Int.castRingHom ℂ)) := by
  apply SparseReplay1009.complex_unit _ sparseTrace7
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit8 : IsUnit ((directMinor data8 sel8).map (Int.castRingHom ℂ)) := by
  apply SparseReplay1009.complex_unit _ sparseTrace8
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit9 : IsUnit ((directMinor data9 sel9).map (Int.castRingHom ℂ)) := by
  apply SparseReplay1009.complex_unit _ sparseTrace9
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit10 : IsUnit ((directMinor data10 sel10).map (Int.castRingHom ℂ)) := by
  apply SparseReplay1009.complex_unit _ sparseTrace10
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit11 : IsUnit ((directMinor data11 sel11).map (Int.castRingHom ℂ)) := by
  apply SparseReplay1009.complex_unit _ sparseTrace11
  decide +kernel

theorem units : RestrictedProviderBridge.UnitObligations :=
  ⟨unit0,unit1,unit2,unit3,unit4,unit5,unit6,unit7,unit8,unit9,unit10,unit11⟩

#print axioms units
end ResearchVerification.Friedland.SquareH2.AllJetUnits
