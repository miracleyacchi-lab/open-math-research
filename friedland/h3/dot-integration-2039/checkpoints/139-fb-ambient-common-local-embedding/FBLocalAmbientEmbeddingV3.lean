import FBAugmentMatrix
import FBBlockSupportedCommonAmbientV3

/- Exact embedding of the selected original local coefficient matrix
   into a slice of one physical global ambient matrix.  The same global
   coefficient may be used more than once in a local formula: sum the
   coefficients, do not pretend they are independent. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K Row Col LRow LCol I:Type*} [Field K]
variable [Fintype Col] [Fintype LCol]

/-- A genuinely surjective local map, with exact row equivalence and
    column readings into the actual ambient matrix, gives an onto row
    slice.  Repeated column labels are handled by actual coefficient sum. -/
theorem ambient_slice_onto_of_local (rowTag:Row→I) (i:I)
    (M:Matrix Row Col K) (L:Matrix LRow LCol K)
    (row:LRow≃TaggedRows rowTag i) (col:LCol→Col)
    (read:∀r c,L r c=M (row r).val (col c))
    (onto:Function.Surjective L.mulVec) : Function.Surjective (ambientSlice rowTag M i).mulVec := by
  classical
  intro target
  obtain ⟨v,hv⟩:=onto (fun r=>target (row r))
  let w:Col→K:=fun c=>∑ d:LCol,if col d=c then v d else 0
  refine ⟨w,?_⟩
  funext r
  have sum : (∑ c:Col,M r.val c*w c)=∑ d:LCol,M r.val (col d)*v d := by
    simp only [w,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_eq_single (col d)]
    · simp
    · intro c _ ne
      have h:col d≠c:=Ne.symm ne
      simp [h]
    · simp
  change (∑ c:Col,M r.val c*w c)=target r
  rw [sum]
  have e:=congrFun hv (row.symm r)
  simpa only [Matrix.mulVec,dotProduct,read,Equiv.apply_symm_apply] using e

section Augment
variable {N U D P H O V T R G:Type*}
variable [DecidableEq N] [DecidableEq D] [DecidableEq O] [DecidableEq T]

def augmentLocalColumn (n:N↪O) (u:U→V) (d:D↪T) (p:P→R) (h:H→G) :
    (U×D)⊕((N×P)⊕H)→(V×T)⊕((O×R)⊕G)
  | .inl ud=>.inl (u ud.1,d ud.2)
  | .inr (.inl np)=>.inr (.inl (n np.1,p np.2))
  | .inr (.inr x)=>.inr (.inr (h x))

/-- Literal readback of every coefficient after source and target row
    embeddings and selected free/radial/correction column labels. -/
theorem local_augment_entry_read (n:N↪O) (u:U→V) (d:D↪T) (p:P→R) (h:H→G)
    (A:Matrix O V K) (B:Matrix R T K) (C:G→Matrix O T K)
    (A0:Matrix N U K) (B0:Matrix P D K) (C0:H→Matrix N D K)
    (aRead:∀ i j,A0 i j=A (n i) (u j))
    (bRead:∀ i j,B0 i j=B (p i) (d j))
    (cRead:∀ h0 i j,C0 h0 i j=C (h h0) (n i) (d j)) :
    ∀r c,augmentMatrix A0 B0 C0 r c=
      augmentMatrix A B C (n r.1,d r.2) (augmentLocalColumn n u d p h c) := by
  rintro ⟨i,j⟩ (⟨u0,d0⟩|(⟨n0,p0⟩|h0))
  · by_cases eq:j=d0
    · subst d0
      simp [augmentMatrix,augmentLocalColumn,aRead]
    · have ne:d j≠d d0:=fun e=>eq (d.injective e)
      simp [augmentMatrix,augmentLocalColumn,eq,ne]
  · by_cases eq:i=n0
    · subst n0
      simp [augmentMatrix,augmentLocalColumn,bRead]
    · have ne:n i≠n n0:=fun e=>eq (n.injective e)
      simp [augmentMatrix,augmentLocalColumn,eq,ne]
  · exact cRead h0 i j
end Augment

#print axioms ambient_slice_onto_of_local
#print axioms local_augment_entry_read
end RectangularH3.FBOriginalV24
