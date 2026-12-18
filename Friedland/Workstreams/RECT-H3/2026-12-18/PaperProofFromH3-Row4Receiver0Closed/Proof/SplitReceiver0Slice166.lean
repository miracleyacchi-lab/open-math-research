import SplitReceiverClosed165
import SplitReceiverSlice166

namespace RectangularH3.SmallWide.Split165
open RectangularH3.Packet RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split166
open RectangularH3.SmallWide.Split158

/-- The entire physical slice for receiver zero in the first paired
format. The marks are chosen before the arbitrary supported tensor. -/
theorem receiver0_full_slice :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118,
      ∀ T : Ambient 15 66 118, (∀ t : Fin 15 × Fin 66 × Fin 118,t.1≠0 → T t=0) →
        T ∈ sameRaw roster next address y z := by
  obtain ⟨y,z,⟨W⟩⟩ := receiver0_ready
  exact ⟨y,z,receiver_ready_supported_tensor roster next address y z 0 W⟩

#print axioms receiver0_full_slice
end RectangularH3.SmallWide.Split165
