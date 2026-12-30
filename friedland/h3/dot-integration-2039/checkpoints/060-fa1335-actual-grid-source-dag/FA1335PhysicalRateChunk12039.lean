import FA1335PhysicalRateChunk02039
namespace RectangularH3.FAActual13352039
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def rateLift96 (i : Fin 16) : Fin ntr := ⟨96+i.val,by omega⟩
theorem rateChunk96 : ∀i:Fin 16,allRateChecks (rateLift96 i) := by decide +kernel
#print axioms rateChunk96
def rateLift112 (i : Fin 16) : Fin ntr := ⟨112+i.val,by omega⟩
theorem rateChunk112 : ∀i:Fin 16,allRateChecks (rateLift112 i) := by decide +kernel
#print axioms rateChunk112
def rateLift128 (i : Fin 16) : Fin ntr := ⟨128+i.val,by omega⟩
theorem rateChunk128 : ∀i:Fin 16,allRateChecks (rateLift128 i) := by decide +kernel
#print axioms rateChunk128
def rateLift144 (i : Fin 16) : Fin ntr := ⟨144+i.val,by omega⟩
theorem rateChunk144 : ∀i:Fin 16,allRateChecks (rateLift144 i) := by decide +kernel
#print axioms rateChunk144
def rateLift160 (i : Fin 16) : Fin ntr := ⟨160+i.val,by omega⟩
theorem rateChunk160 : ∀i:Fin 16,allRateChecks (rateLift160 i) := by decide +kernel
#print axioms rateChunk160
def rateLift176 (i : Fin 16) : Fin ntr := ⟨176+i.val,by omega⟩
theorem rateChunk176 : ∀i:Fin 16,allRateChecks (rateLift176 i) := by decide +kernel
#print axioms rateChunk176
end RectangularH3.FAActual13352039
