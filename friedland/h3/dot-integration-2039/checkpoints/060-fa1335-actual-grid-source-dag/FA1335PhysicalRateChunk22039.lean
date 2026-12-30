import FA1335PhysicalRateChunk02039
namespace RectangularH3.FAActual13352039
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def rateLift192 (i : Fin 16) : Fin ntr := ⟨192+i.val,by omega⟩
theorem rateChunk192 : ∀i:Fin 16,allRateChecks (rateLift192 i) := by decide +kernel
#print axioms rateChunk192
def rateLift208 (i : Fin 16) : Fin ntr := ⟨208+i.val,by omega⟩
theorem rateChunk208 : ∀i:Fin 16,allRateChecks (rateLift208 i) := by decide +kernel
#print axioms rateChunk208
def rateLift224 (i : Fin 16) : Fin ntr := ⟨224+i.val,by omega⟩
theorem rateChunk224 : ∀i:Fin 16,allRateChecks (rateLift224 i) := by decide +kernel
#print axioms rateChunk224
def rateLift240 (i : Fin 16) : Fin ntr := ⟨240+i.val,by omega⟩
theorem rateChunk240 : ∀i:Fin 16,allRateChecks (rateLift240 i) := by decide +kernel
#print axioms rateChunk240
def rateLift256 (i : Fin 2) : Fin ntr := ⟨256+i.val,by omega⟩
theorem rateChunk256 : ∀i:Fin 2,allRateChecks (rateLift256 i) := by decide +kernel
#print axioms rateChunk256
end RectangularH3.FAActual13352039
