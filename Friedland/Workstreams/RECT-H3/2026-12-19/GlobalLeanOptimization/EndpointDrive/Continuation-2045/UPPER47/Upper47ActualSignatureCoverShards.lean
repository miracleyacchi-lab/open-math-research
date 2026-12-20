import Upper47LiteralOccurrences
namespace RectangularH3.External.Upper47
def signatureOf (R : OriginalRecord) (g h : OriginalGroup) (self : Bool) : List Nat :=
  [R.a,R.cut,g.width,g.corank,g.mark,h.width,h.corank,h.mark,if self then 1 else 0]
def OriginalRecord.actualSignatures (R : OriginalRecord) : List (List Nat) :=
  R.groups.zipIdx.flatMap fun (g,i) => R.groups.zipIdx.map fun (h,j) => signatureOf R g h (i==j)
private def checkedOriginalRecord (keys : List (List Nat)) (r : OriginalRecord) : Bool :=
  r.actualSignatures.eraseDups.all (fun k => keys.contains k)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkedPart00 :
    ((originalRecords.drop 0).take 4).all (checkedOriginalRecord (literal117.map LiteralKey.signature)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkedPart01 :
    ((originalRecords.drop 4).take 4).all (checkedOriginalRecord (literal117.map LiteralKey.signature)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkedPart02 :
    ((originalRecords.drop 8).take 4).all (checkedOriginalRecord (literal117.map LiteralKey.signature)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkedPart03 :
    ((originalRecords.drop 12).take 4).all (checkedOriginalRecord (literal117.map LiteralKey.signature)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkedPart04 :
    ((originalRecords.drop 16).take 4).all (checkedOriginalRecord (literal117.map LiteralKey.signature)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkedPart05 :
    ((originalRecords.drop 20).take 4).all (checkedOriginalRecord (literal117.map LiteralKey.signature)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkedPart06 :
    ((originalRecords.drop 24).take 4).all (checkedOriginalRecord (literal117.map LiteralKey.signature)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkedPart07 :
    ((originalRecords.drop 28).take 4).all (checkedOriginalRecord (literal117.map LiteralKey.signature)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkedPart08 :
    ((originalRecords.drop 32).take 4).all (checkedOriginalRecord (literal117.map LiteralKey.signature)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkedPart09 :
    ((originalRecords.drop 36).take 4).all (checkedOriginalRecord (literal117.map LiteralKey.signature)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkedPart10 :
    ((originalRecords.drop 40).take 4).all (checkedOriginalRecord (literal117.map LiteralKey.signature)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkedPart11 :
    ((originalRecords.drop 44).take 4).all (checkedOriginalRecord (literal117.map LiteralKey.signature)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkedAllOriginalRecords :
    originalRecords.all (checkedOriginalRecord (literal117.map LiteralKey.signature)) = true := by
  change (((originalRecords.drop 0).take 4) ++ ((originalRecords.drop 4).take 4) ++ ((originalRecords.drop 8).take 4) ++ ((originalRecords.drop 12).take 4) ++ ((originalRecords.drop 16).take 4) ++ ((originalRecords.drop 20).take 4) ++ ((originalRecords.drop 24).take 4) ++ ((originalRecords.drop 28).take 4) ++ ((originalRecords.drop 32).take 4) ++ ((originalRecords.drop 36).take 4) ++ ((originalRecords.drop 40).take 4) ++ ((originalRecords.drop 44).take 4)).all (checkedOriginalRecord (literal117.map LiteralKey.signature)) = true
  simp only [List.all_append, checkedPart00, checkedPart01, checkedPart02, checkedPart03, checkedPart04, checkedPart05, checkedPart06, checkedPart07, checkedPart08, checkedPart09, checkedPart10, checkedPart11, Bool.and_true]

theorem all_physical_original_pairs (r : OriginalRecord) (hr : r ∈ originalRecords)
    (g h : OriginalGroup) (i j : ℕ) (hi : (g,i) ∈ r.groups.zipIdx) (hj : (h,j) ∈ r.groups.zipIdx) :
    ∃ k ∈ literal117, k.signature = signatureOf r g h (i==j) := by
  have h₁ := List.all_eq_true.mp checkedAllOriginalRecords r hr
  have h₂ : signatureOf r g h (i==j) ∈ r.actualSignatures :=
    List.mem_flatMap.mpr ⟨(g,i), hi, List.mem_map.mpr ⟨(h,j),hj,rfl⟩⟩
  have h₃ := List.all_eq_true.mp h₁ _ (List.mem_eraseDups.mpr h₂)
  exact List.mem_map.mp (List.contains_iff_mem.mp h₃)
#print axioms all_physical_original_pairs
end RectangularH3.External.Upper47
