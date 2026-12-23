import FourPairedP2Actual1550
namespace RectangularH3.Four.V24
open Polynomial
noncomputable section

/-- Actual long marked interval: at every fixed nonzero A0 the
shortened predecessor powers 0..u−2, multiplied by 1−T/A0, and one
constant give the required target polynomial exactly. -/
theorem paired_long_mark_poly1716 {u:ℕ} (hu:2≤u) (A:ℂ) (hA:A≠0)
    (f:ℂ[X]) (hf:f.natDegree<u):
    ∃p:ℂ[X],p.natDegree<u-1 ∧
      f=(1-C A⁻¹*X)*p+C (f.eval A) := by
  have hRoot:IsRoot (f-C (f.eval A)) A:=by simp [IsRoot]
  obtain ⟨g,hg⟩:=dvd_iff_isRoot.mpr hRoot
  have hD:(f-C (f.eval A)).natDegree<u:=by
    exact (natDegree_sub_le _ _).trans_lt (by simpa using hf)
  have hgD:g.natDegree<u-1:=by
    by_cases hg0:g=0
    · simp [hg0];omega
    · rw [hg,natDegree_mul (X_sub_C_ne_zero A) hg0,natDegree_X_sub_C] at hD
      omega
  let p:=C (-A)*g
  refine ⟨p,?_,?_⟩
  · exact (natDegree_mul_le : p.natDegree≤(C (-A)).natDegree+g.natDegree).trans_lt
      (by simpa using hgD)
  · have hs:(1-C A⁻¹*X)*C (-A)=X-C A:=by
      rw [sub_mul,one_mul,mul_right_comm (C A⁻¹) X (C (-A)),←map_mul]
      simp [hA]
      ring
    unfold p
    rw [←mul_assoc,hs,←hg]
    ring

/-- Actual short marked interval: one constant plus powers 1..u−2
suffices. The nonconstant polynomial has zero constant and its
scaled family specializes at the same boundary x=0 to f. -/
theorem paired_short_mark_poly1716 {u:ℕ} (_hu:2≤u)
    (f:ℂ[X]) (hf:f.natDegree<u-1) :
    ∃p:ℂ[X],p.natDegree<u-1 ∧ p.coeff 0=0 ∧
      (1-C (0:ℂ)*X)*p+C (f.coeff 0)=f := by
  let p:=f-C (f.coeff 0)
  refine ⟨p,?_,?_,?_⟩
  · exact (natDegree_sub_le _ _).trans_lt (by simpa using hf)
  · simp [p]
  · simp [p]

#print axioms paired_long_mark_poly1716
#print axioms paired_short_mark_poly1716
end
end RectangularH3.Four.V24
