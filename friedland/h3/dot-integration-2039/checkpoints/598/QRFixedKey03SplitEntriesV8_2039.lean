import QRFixedKey03SplitJVV7_2039
import QRFixedKey03MediumPackedFWReadV1_2039
namespace RectangularH3.FAOriginalQR2039.FixedKey03
open Matrix RectangularH3.FBOriginalV24
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def idxD (j:Fin 42):Fin 3:=⟨j.val/14,by omega⟩
def idxG (j:Fin 42):Fin 14:=⟨j.val%14,by omega⟩
def flat : Fin 3×Fin 14≃Fin 42 where
  toFun j:=⟨j.1.val*14+j.2.val,by have :=j.1.isLt;have :=j.2.isLt;omega⟩
  invFun j:=(idxD j,idxG j)
  left_inv:=by rintro ⟨j,g⟩;apply Prod.ext <;> apply Fin.ext <;> dsimp [idxD,idxG] <;> omega
  right_inv:=by intro j;apply Fin.ext;dsimp [idxD,idxG];omega
theorem entryRaw : ∀ i j:Fin 42,M i j=JV (idxD j) i*FW (idxG j) i := by
  intro i
  fin_cases i <;> decide +kernel
theorem entries (i j:Fin 42):M i j=J.mulVec (fun n=>(qrIntegerV factors (pick i) n:K)) (flat.symm j).1*
   F.mulVec (fun n=>(qrIntegerW factors (pick i) n:K)) (flat.symm j).2 := by
  change M i j=J.mulVec _ (idxD j)*F.mulVec _ (idxG j)
  rw [JVRead,FWRead]
  exact entryRaw i j
#print axioms entryRaw
#print axioms entries
end
end RectangularH3.FAOriginalQR2039.FixedKey03
