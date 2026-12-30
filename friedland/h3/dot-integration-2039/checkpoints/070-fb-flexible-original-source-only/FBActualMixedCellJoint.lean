import FBRoutedJointSharedSum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.Eval

/- The literal two-h probe rows are actual shared product cells.
   The main joint owner matrix projects their true values using the same
   physical support G=N*F. This isolates the exact core of the original
   strong50 joint argument without the stronger common-dx alias bank. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K I P S Q C E H : Type*} [Field K]
variable [Fintype I] [Fintype P] [Fintype S] [Fintype C] [Fintype E] [Fintype H]
variable [DecidableEq I] [DecidableEq Q]

/-- Full actual row rank of the shared probe implies injectivity on its
    coefficient space. -/
omit [Fintype I] [Fintype P] [Fintype C] [Fintype E] [DecidableEq I] [DecidableEq Q] in
theorem shared_probe_transpose_injective (B : Matrix S H K)
    (hr : Fintype.card S ≤ B.rank) : Function.Injective B.transpose.mulVec := by
  classical
  have hi : LinearIndependent K B.row := by
    rw [linearIndependent_iff_card_le_finrank_span, ← Matrix.rank_eq_finrank_span_row]
    exact hr
  have hk (w : S→K) (hw : B.transpose.mulVec w=0) : w=0 := by
    have hs : (∑ j : S,w j • B.row j)=0 := by
      funext h
      have eq := congrFun hw h
      simpa [Matrix.mulVec,dotProduct,mul_comm] using eq
    funext j
    exact (Fintype.linearIndependent_iff.mp hi) w hs j
  intro v w eq
  have hz : B.transpose.mulVec (v-w)=0 := by
    rw [Matrix.mulVec_sub,eq,sub_self]
  exact sub_eq_zero.mp (hk _ hz)

/-- The actual joint owner block is injective if the true two-h mixed-cell
    probes have full row rank. All private rows may have arbitrary values;
    the only constraints on shared rows are their literal product-cell
    values in one common physical support G=N*F. -/
theorem actual_mixed_cell_joint_injective
    (idx : I→P⊕S→Q) (V : Matrix Q C K) (N : Matrix C E K)
    (F : Matrix E H K) (G : Matrix C H K) (Z : I→Matrix S C K)
    (hNG : N*F=G)
    (privUnique : ∀ i p j l,idx i (.inl p)=idx j l → (i,Sum.inl p)=(j,l))
    (sharedRows : ∀ i s c,V (idx i (.inr s)) c=Z i s c)
    (rankProbe : ∀ i,Fintype.card S ≤ (Z i*G).rank) :
    Function.Injective (routedJoint idx
      (fun i h l=>(V*N*F) (idx i l) h)).mulVec := by
  classical
  apply routedJoint_private_shared_sum _ _ privUnique
  intro i
  have heq : ((fun h l=>(V*N*F) (idx i l) h) : Matrix H (P⊕S) K).submatrix id Sum.inr
      = (Z i*G).transpose := by
    rw [Matrix.mul_assoc,hNG]
    ext h s
    simp only [Matrix.submatrix_apply,id,Matrix.transpose_apply,Matrix.mul_apply,sharedRows]
  rw [heq]
  exact shared_probe_transpose_injective _ (rankProbe i)

/-- Exact value of the original polynomial joint block, in the literal
    globally routed form (same type and entry formula as highJointBlockPoly2227). -/
noncomputable def routedJointPoly (idx : I→P⊕S→Q) (A : Q→E→K) :
    Matrix (Q⊕(I×H)) (I×(P⊕S)) (MvPolynomial (E×H) K) :=
  fun j it => match j with
    | .inl q => if idx it.1 it.2=q then 1 else 0
    | .inr ih => if it.1=ih.1 then ∑ e : E,MvPolynomial.C (A (idx it.1 it.2) e) * MvPolynomial.X (e,ih.2) else 0

omit [Fintype I] [Fintype P] [Fintype S] [Fintype C] [Fintype H] in
theorem routedJointPoly_eval
    (idx : I→P⊕S→Q) (A : Q→E→K) (F : Matrix E H K) :
    (routedJointPoly idx A).map (MvPolynomial.eval (fun j=>F j.1 j.2)) =
      routedJoint idx (fun i h l=>((A : Matrix Q E K)*F) (idx i l) h) := by
  classical
  ext row col
  rcases row with q|ih
  · by_cases h : idx col.1 col.2=q <;> simp [routedJointPoly,routedJoint,h]
  · by_cases h : col.1=ih.1
    · have he : ih.1=col.1 := h.symm
      simp [routedJointPoly,routedJoint,h,Matrix.mul_apply,he]
    · simp [routedJointPoly,routedJoint,h]

#print axioms shared_probe_transpose_injective
#print axioms actual_mixed_cell_joint_injective
#print axioms routedJointPoly_eval
end RectangularH3.FBOriginalV24
