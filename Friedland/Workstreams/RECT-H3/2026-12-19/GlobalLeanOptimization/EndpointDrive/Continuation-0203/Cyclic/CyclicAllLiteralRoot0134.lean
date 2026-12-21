import CyclicAllLocalProjected0134
import CyclicLiteralReceiver00134
import CyclicLiteralReceiver10134
import CyclicLiteralReceiver20134
import CyclicLiteralReceiver30134
import CyclicLiteralReceiver40134
import CyclicLiteralReceiver50134
import CyclicLiteralReceiver60134
import CyclicLiteralReceiver70134
import CyclicLiteralReceiver80134
import CyclicLiteralReceiver90134
import CyclicLiteralReceiver100134
import CyclicLiteralReceiver110134
import CyclicLiteralReceiver120134
import CyclicLiteralReceiver130134
import CyclicLiteralReceiver140134
import CyclicLiteralReceiver150134
import CyclicLiteralReceiver160134
import CyclicLiteralReceiver170134
import CyclicLiteralReceiver180134
import CyclicLiteralReceiver190134
import CyclicLiteralReceiver200134
import CyclicLiteralReceiver210134
import CyclicLiteralReceiver220134
import CyclicLiteralReceiver230134
import CyclicLiteralReceiver240134

namespace RectangularH3.G29OneTarget

/-- Each successful case consumes the original data for that receiver;
no receiver rank is transported by a cyclic guess. -/
def allLiteralReceiverData0134 (g : Fin 25) : ActualReceiverData0134 g :=
  match g with
  | ⟨0, _⟩ => actualReceiverData00134
  | ⟨1, _⟩ => actualReceiverData10134
  | ⟨2, _⟩ => actualReceiverData20134
  | ⟨3, _⟩ => actualReceiverData30134
  | ⟨4, _⟩ => actualReceiverData40134
  | ⟨5, _⟩ => actualReceiverData50134
  | ⟨6, _⟩ => actualReceiverData60134
  | ⟨7, _⟩ => actualReceiverData70134
  | ⟨8, _⟩ => actualReceiverData80134
  | ⟨9, _⟩ => actualReceiverData90134
  | ⟨10, _⟩ => actualReceiverData100134
  | ⟨11, _⟩ => actualReceiverData110134
  | ⟨12, _⟩ => actualReceiverData120134
  | ⟨13, _⟩ => actualReceiverData130134
  | ⟨14, _⟩ => actualReceiverData140134
  | ⟨15, _⟩ => actualReceiverData150134
  | ⟨16, _⟩ => actualReceiverData160134
  | ⟨17, _⟩ => actualReceiverData170134
  | ⟨18, _⟩ => actualReceiverData180134
  | ⟨19, _⟩ => actualReceiverData190134
  | ⟨20, _⟩ => actualReceiverData200134
  | ⟨21, _⟩ => actualReceiverData210134
  | ⟨22, _⟩ => actualReceiverData220134
  | ⟨23, _⟩ => actualReceiverData230134
  | ⟨24, _⟩ => actualReceiverData240134
  | ⟨n+25, hn⟩ => False.elim (by have hh : n + 25 < 25 := hn; omega)

/-- All 25 original receiver labels, each with a real physical raw witness
of the exact polynomial matrix on the original marks. -/
theorem all_receiver_native_projected0203 (g : Fin 25) :
    ∃ t : RawYZ2320 → ℂ,
      Function.Surjective (nativeStartProjection g) ∧
      Function.Surjective (zPlaceProjection g) ∧
      (nativeStartProjection g).ker = yRemoved2320 t g ∧
      (zPlaceProjection g).ker = zRemoved2320 t g ∧
      Function.Surjective (cyclicProjectedCompletion0005 nativeGroup2342 nativeCenter2342
        nativeSpeed2342 (fun _ k => k) g t (nativeStartProjection g) (zPlaceProjection g)) :=
  receiver_native_projected0134 (allLiteralReceiverData0134 g)

theorem grid_g29_literal0134 : GridSpan 25 47 75 608 := by
  apply grid_of_native_receiver_witnesses0027
  intro g
  obtain ⟨t,hP,hQ,hY,hZ,hρ⟩ := all_receiver_native_projected0203 g
  exact ⟨t,nativeStartProjection g,zPlaceProjection g,hP,hQ,hY,hZ,hρ⟩

#print axioms all_receiver_native_projected0203
#print axioms grid_g29_literal0134
end RectangularH3.G29OneTarget
