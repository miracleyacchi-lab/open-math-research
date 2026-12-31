import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Sum

/- Actual direct sum of different real free-source group blocks. Used in
   pair5 where two source colors have 5 groups and third color has 4.
   It is a block diagonal matrix on DISJOINT actual product columns. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K N1 N2 U1 U2 W1 W2 : Type*} [CommRing K]

def physicalDirectSum (A:Matrix N1 U1 K) (B:Matrix N2 U2 K):Matrix (N1⊕N2) (U1⊕U2) K :=
  fun i j=>match i,j with
  | .inl i,.inl j=>A i j
  | .inr i,.inr j=>B i j
  | _,_=>0

variable [Fintype N1] [Fintype N2] [Fintype U1] [Fintype U2]

omit [Fintype N1] [Fintype N2] in
theorem physicalDirectSum_left (A:Matrix N1 U1 K) (B:Matrix N2 U2 K) (z:U1⊕U2→K) (i:N1) :
    (physicalDirectSum A B).mulVec z (.inl i)=A.mulVec (fun j=>z (.inl j)) i := by
  classical
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,physicalDirectSum]

omit [Fintype N1] [Fintype N2] in
theorem physicalDirectSum_right (A:Matrix N1 U1 K) (B:Matrix N2 U2 K) (z:U1⊕U2→K) (i:N2) :
    (physicalDirectSum A B).mulVec z (.inr i)=B.mulVec (fun j=>z (.inr j)) i := by
  classical
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,physicalDirectSum]

/-- Exact true range-kernel identity for two disjoint physical free blocks. -/
theorem physicalDirectSum_kernel (A:Matrix N1 U1 K) (B:Matrix N2 U2 K)
    (J:Matrix W1 N1 K) (F:Matrix W2 N2 K)
    (hA:∀z:N1→K,J.mulVec z=0→∃v:U1→K,A.mulVec v=z)
    (hB:∀z:N2→K,F.mulVec z=0→∃v:U2→K,B.mulVec v=z)
    (z:N1⊕N2→K) (hz:(physicalDirectSum J F).mulVec z=0) :
    ∃v:U1⊕U2→K,(physicalDirectSum A B).mulVec v=z := by
  have h1:J.mulVec (fun i=>z (.inl i))=0 := by
    funext j
    have e:=congrFun hz (.inl j)
    rwa [physicalDirectSum_left] at e
  have h2:F.mulVec (fun i=>z (.inr i))=0 := by
    funext j
    have e:=congrFun hz (.inr j)
    rwa [physicalDirectSum_right] at e
  obtain ⟨u,hu⟩:=hA _ h1
  obtain ⟨v,hv⟩:=hB _ h2
  refine ⟨Sum.elim u v,?_⟩
  funext i
  rcases i with i|i
  · rw [physicalDirectSum_left]
    exact congrFun hu i
  · rw [physicalDirectSum_right]
    exact congrFun hv i

#print axioms physicalDirectSum_left
#print axioms physicalDirectSum_right
#print axioms physicalDirectSum_kernel
end RectangularH3.FBOriginalV24
