import FBLocalAmbientEmbeddingV3

/- Reuse the already ACCEPTED actual local-to-global entry read and
   coefficient extension theorem in the one-tag special case. Adding all
   legitimate local correction labels to a prior selected witness never
   invents a new independent velocity. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K N U D P H HS:Type*} [Field K]
variable [Fintype N] [Fintype U] [Fintype D] [Fintype P] [Fintype H] [Fintype HS]
variable [DecidableEq N] [DecidableEq D]

theorem v4_selected_into_full_ambient
    (A:Matrix N U K) (B:Matrix P D K) (C:H→Matrix N D K)
    (A0:Matrix N U K) (B0:Matrix P D K) (C0:HS→Matrix N D K)
    (labels:HS→H) (aRead:A0=A) (bRead:B0=B)
    (cRead:∀h,C0 h=C (labels h))
    (onto:∀R:Matrix N D K,∃X:Matrix U D K,∃Y:Matrix N P K,∃l:HS→K,
      A0*X+Y*B0+(∑ h,l h•C0 h)=R) :
    Function.Surjective (augmentMatrix A B C).mulVec := by
  classical
  let rowTag:N×D→Unit:=fun _=>()
  let colTag:(U×D)⊕((N×P)⊕H)→Unit:=fun _=>()
  let row:N×D≃TaggedRows rowTag ():=
    ⟨fun r=>⟨r,rfl⟩,Subtype.val,fun _=>rfl,fun r=>Subtype.ext rfl⟩
  let col:=augmentLocalColumn (Equiv.refl N).toEmbedding (id:U→U)
      (Equiv.refl D).toEmbedding (id:P→P) labels
  have read:∀r c,augmentMatrix A0 B0 C0 r c=(augmentMatrix A B C) (row r).val (col c) := by
    exact local_augment_entry_read (Equiv.refl N).toEmbedding id (Equiv.refl D).toEmbedding id labels
      A B C A0 B0 C0 (fun i j=>congrFun (congrFun aRead i) j)
      (fun i j=>congrFun (congrFun bRead i) j) (fun h i j=>congrFun (congrFun (cRead h) i) j)
  have sur:=ambient_slice_onto_of_local rowTag () (augmentMatrix A B C) (augmentMatrix A0 B0 C0) row col read
    (augmentMatrix_surjective A0 B0 C0 onto)
  apply supported_ambient_from_slices rowTag colTag (augmentMatrix A B C)
  · intro r c ne
    exact False.elim (ne rfl)
  · rintro ⟨⟩
    exact sur

#print axioms v4_selected_into_full_ambient
end RectangularH3.FBOriginalV24
