import SplitReceiverData165
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split165
open Matrix RectangularH3.Packet RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159.Pilot

theorem all_incoming_of_data (W : Receiver0Data) (g : Fin 15) :
    Function.Surjective (fun X : Fin (m (next.symm g)) → ℂ =>
      vecMul X (labels (midRaw W.p) (lab roster (next.symm g)) * Hc (frames W.A W.B) W.p g)) := by
  obtain ⟨i,rfl⟩ := next.surjective g
  rw [next.symm_apply_apply]
  let j : Pick i := Fin.castLEEmb (by fin_cases i <;> decide)
  exact incoming_of_selected (b:=66) (s:=m (next i)) (n:=m i)
    (labels (midRaw W.p) (lab roster i)*Hc (frames W.A W.B) W.p (next i)) j (W.pivots i j)

#print axioms all_incoming_of_data
end RectangularH3.SmallWide.Split165
