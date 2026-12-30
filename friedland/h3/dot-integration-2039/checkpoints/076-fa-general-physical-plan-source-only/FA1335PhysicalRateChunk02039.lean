import FA1335PhysicalRateReduced2039
namespace RectangularH3.FAActual13352039
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def rateLift0 (i : Fin 16) : Fin ntr := ⟨0+i.val,by change 0+i.val<258;omega⟩
theorem rateChunk0 : ∀i:Fin 16,allReducedRateChecks (rateLift0 i) := by decide +kernel
#print axioms rateChunk0
def rateLift16 (i : Fin 16) : Fin ntr := ⟨16+i.val,by change 16+i.val<258;omega⟩
theorem rateChunk16 : ∀i:Fin 16,allReducedRateChecks (rateLift16 i) := by decide +kernel
#print axioms rateChunk16
def rateLift32 (i : Fin 16) : Fin ntr := ⟨32+i.val,by change 32+i.val<258;omega⟩
theorem rateChunk32 : ∀i:Fin 16,allReducedRateChecks (rateLift32 i) := by decide +kernel
#print axioms rateChunk32
def rateLift48 (i : Fin 16) : Fin ntr := ⟨48+i.val,by change 48+i.val<258;omega⟩
theorem rateChunk48 : ∀i:Fin 16,allReducedRateChecks (rateLift48 i) := by decide +kernel
#print axioms rateChunk48
def rateLift64 (i : Fin 16) : Fin ntr := ⟨64+i.val,by change 64+i.val<258;omega⟩
theorem rateChunk64 : ∀i:Fin 16,allReducedRateChecks (rateLift64 i) := by decide +kernel
#print axioms rateChunk64
def rateLift80 (i : Fin 16) : Fin ntr := ⟨80+i.val,by change 80+i.val<258;omega⟩
theorem rateChunk80 : ∀i:Fin 16,allReducedRateChecks (rateLift80 i) := by decide +kernel
#print axioms rateChunk80
end RectangularH3.FAActual13352039
