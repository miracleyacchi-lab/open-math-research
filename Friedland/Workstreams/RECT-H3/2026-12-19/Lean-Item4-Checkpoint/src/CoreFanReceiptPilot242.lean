import CoreFanRosterGlue234
import CoreFanCert00W200Seed228
import CoreFanCert01W200Seed228

namespace RectangularH3.FortyEight.SmallWide

theorem fan_first_receipts242 :
    fanRankGate234 (fanReceiptKeys232.get ⟨0,by decide⟩) ∧
      fanRankGate234 (fanReceiptKeys232.get ⟨1,by decide⟩) := by
  constructor
  · change fanCrossGate234 9 6 1 3 1 3
    intro h
    exact Certificate00W200.pilotChartOpen
  · change fanDiagGate234 9 6 1 3
    intro h
    exact Certificate01W200.pilotChartOpen

#print axioms fan_first_receipts242
end RectangularH3.FortyEight.SmallWide
