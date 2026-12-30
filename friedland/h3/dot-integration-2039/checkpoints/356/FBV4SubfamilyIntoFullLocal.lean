import FBLocalAmbientEmbeddingV3

/- Selected true local rows/columns can be reindexed into the standard
   original local template without requiring a free-column permutation.
   Row equivalence covers the WHOLE target, while correction/free/radial
   labels may be any actual subfamily, including repeated labels. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K N U D P H N0 U0 D0 P0 H0:Type*} [Field K]
variable [Fintype N] [Fintype U] [Fintype D] [Fintype P] [Fintype H]
variable [Fintype N0] [Fintype U0] [Fintype D0] [Fintype P0] [Fintype H0]
variable [DecidableEq N] [DecidableEq D] [DecidableEq N0] [DecidableEq D0]

theorem v4_actual_subfamily_into_full
    (n:N0≃N) (d:D0≃D) (u:U0→U) (p:P0→P) (h:H0→H)
    (A:Matrix N U K) (B:Matrix P D K) (C:H→Matrix N D K)
    (A0:Matrix N0 U0 K) (B0:Matrix P0 D0 K) (C0:H0→Matrix N0 D0 K)
    (aRead:∀i j,A0 i j=A (n i) (u j)) (bRead:∀i j,B0 i j=B (p i) (d j))
    (cRead:∀h0 i j,C0 h0 i j=C (h h0) (n i) (d j))
    (onto:∀T:Matrix N0 D0 K,∃X:Matrix U0 D0 K,∃Y:Matrix N0 P0 K,∃l:H0→K,
      A0*X+Y*B0+(∑ h0,l h0•C0 h0)=T):Function.Surjective (augmentMatrix A B C).mulVec := by
  classical
  let rowTag:N×D→Unit:=fun _=>()
  let colTag:(U×D)⊕((N×P)⊕H)→Unit:=fun _=>()
  let allRows:N×D≃TaggedRows rowTag ():=⟨fun r=>⟨r,rfl⟩,Subtype.val,fun _=>rfl,fun r=>Subtype.ext rfl⟩
  let row:(N0×D0)≃TaggedRows rowTag ():=(n.prodCongr d).trans allRows
  let col:=augmentLocalColumn n.toEmbedding u d.toEmbedding p h
  have read:∀r c,augmentMatrix A0 B0 C0 r c=(augmentMatrix A B C) (row r).val (col c) :=
    local_augment_entry_read n.toEmbedding u d.toEmbedding p h A B C A0 B0 C0 aRead bRead cRead
  have sur:=ambient_slice_onto_of_local rowTag () (augmentMatrix A B C) (augmentMatrix A0 B0 C0) row col read
    (augmentMatrix_surjective A0 B0 C0 onto)
  apply supported_ambient_from_slices rowTag colTag (augmentMatrix A B C)
  · intro r c ne;exact False.elim (ne rfl)
  · rintro ⟨⟩;exact sur

#print axioms v4_actual_subfamily_into_full
end RectangularH3.FBOriginalV24
