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
private theorem allOriginalRecordsChecked :
    originalRecords.all (checkedOriginalRecord (literal117.map LiteralKey.signature)) = true := by
  decide +kernel
theorem all_physical_original_pairs (r : OriginalRecord) (hr : r ∈ originalRecords)
    (g h : OriginalGroup) (i j : ℕ) (hi : (g,i) ∈ r.groups.zipIdx) (hj : (h,j) ∈ r.groups.zipIdx) :
    ∃ k ∈ literal117, k.signature = signatureOf r g h (i==j) := by
  have h₁ := List.all_eq_true.mp allOriginalRecordsChecked r hr
  have h₂ : signatureOf r g h (i==j) ∈ r.actualSignatures :=
    List.mem_flatMap.mpr ⟨(g,i), hi, List.mem_map.mpr ⟨(h,j),hj,rfl⟩⟩
  have h₃ := List.all_eq_true.mp h₁ _ (List.mem_eraseDups.mpr h₂)
  exact List.mem_map.mp (List.contains_iff_mem.mp h₃)
#print axioms all_physical_original_pairs
end RectangularH3.External.Upper47
