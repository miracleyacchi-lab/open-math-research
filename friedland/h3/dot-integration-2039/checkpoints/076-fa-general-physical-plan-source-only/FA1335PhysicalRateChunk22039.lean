import FA1335PhysicalRateReduced2039
namespace RectangularH3.FAActual13352039
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def rateLift192 (i : Fin 16) : Fin ntr := ⟨192+i.val,by change 192+i.val<258;omega⟩
theorem rateChunk192 : ∀i:Fin 16,allReducedRateChecks (rateLift192 i) := by decide +kernel
#print axioms rateChunk192
def rateLift208 (i : Fin 16) : Fin ntr := ⟨208+i.val,by change 208+i.val<258;omega⟩
theorem rateChunk208 : ∀i:Fin 16,allReducedRateChecks (rateLift208 i) := by decide +kernel
#print axioms rateChunk208
def rateLift224 (i : Fin 16) : Fin ntr := ⟨224+i.val,by change 224+i.val<258;omega⟩
theorem rateChunk224 : ∀i:Fin 16,allReducedRateChecks (rateLift224 i) := by decide +kernel
#print axioms rateChunk224
def rateLift240 (i : Fin 16) : Fin ntr := ⟨240+i.val,by change 240+i.val<258;omega⟩
theorem rateChunk240 : ∀i:Fin 16,allReducedRateChecks (rateLift240 i) := by decide +kernel
#print axioms rateChunk240
def rateLift256 (i : Fin 2) : Fin ntr := ⟨256+i.val,by change 256+i.val<258;omega⟩
theorem rateChunk256 : ∀i:Fin 2,allReducedRateChecks (rateLift256 i) := by decide +kernel
#print axioms rateChunk256
end RectangularH3.FAActual13352039
