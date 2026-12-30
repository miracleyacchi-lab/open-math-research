import FA1335PhysicalOwnerChecks2039
namespace RectangularH3.FAActual13352039
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def allRateChecks (p : Fin ntr) : Prop :=
  orderOK p (source p) ∧
  (∀i:Fin b,src p i=true→ orderOK p (basis p i)) ∧
  (∀i:Fin a,leadCode p (source p) i=expectedCode p (source p) i) ∧
  (∀z:Fin b,src p z=true→∀i:Fin a,leadCode p (basis p z) i=expectedCode p (basis p z) i)
instance allRateDecidable (p : Fin ntr) : Decidable (allRateChecks p) := by unfold allRateChecks;infer_instance
def rateLift0 (i : Fin 16) : Fin ntr := ⟨0+i.val,by omega⟩
theorem rateChunk0 : ∀i:Fin 16,allRateChecks (rateLift0 i) := by decide +kernel
#print axioms rateChunk0
def rateLift16 (i : Fin 16) : Fin ntr := ⟨16+i.val,by omega⟩
theorem rateChunk16 : ∀i:Fin 16,allRateChecks (rateLift16 i) := by decide +kernel
#print axioms rateChunk16
def rateLift32 (i : Fin 16) : Fin ntr := ⟨32+i.val,by omega⟩
theorem rateChunk32 : ∀i:Fin 16,allRateChecks (rateLift32 i) := by decide +kernel
#print axioms rateChunk32
def rateLift48 (i : Fin 16) : Fin ntr := ⟨48+i.val,by omega⟩
theorem rateChunk48 : ∀i:Fin 16,allRateChecks (rateLift48 i) := by decide +kernel
#print axioms rateChunk48
def rateLift64 (i : Fin 16) : Fin ntr := ⟨64+i.val,by omega⟩
theorem rateChunk64 : ∀i:Fin 16,allRateChecks (rateLift64 i) := by decide +kernel
#print axioms rateChunk64
def rateLift80 (i : Fin 16) : Fin ntr := ⟨80+i.val,by omega⟩
theorem rateChunk80 : ∀i:Fin 16,allRateChecks (rateLift80 i) := by decide +kernel
#print axioms rateChunk80
end RectangularH3.FAActual13352039
