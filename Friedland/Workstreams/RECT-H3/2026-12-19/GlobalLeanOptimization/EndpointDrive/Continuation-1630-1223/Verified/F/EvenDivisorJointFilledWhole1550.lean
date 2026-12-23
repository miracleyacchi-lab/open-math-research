import EvenDivisorJointFilledWholeSource1550
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
noncomputable section

/-- Filled whole-column branch on the original joint raw space. The
target form is killed by the active tests without needing extra
ordinary points. This includes the aligned filled case v=0. -/
theorem filled_whole_joint_generic1550 {l q v s R q₀:ℕ}
    (hl:0<l) (hq:0<q) (hvl:v<l) (hR:0<R) (hk:R+2≤s+2)
    (hm:q*l+v=(s+2)+2*(R+q₀*s)) (hCap:s+2≤q*(R+2)) :
    let B:=(s+2)+R+q₀*s
    let m:=q*l+v
    ∃ u:ℕ, Generic (fun p:JointRaw1550 m l B (s+2) q₀→ℂ =>
      (∀ i,Function.Surjective (jointPriorRaw1550 p i).mulVec) ∧
      ∃ w:Fin R→Fin m→PriorCols1550 m q₀→ℂ,
        (∀ j i,(jointPriorRaw1550 p i).mulVec (w j i)=0) ∧
        Function.Injective (jointMarkedRaw1550 p w u).mulVec) := by
  obtain ⟨p0,w0,u,_,hPrior,hw,hRank⟩:=joint_filled_whole_source1550 hl hq hvl hR hk hm hCap
  exact ⟨u,generic_joint_marked_inj1550 p0 w0 u hPrior hw hRank⟩
#print axioms filled_whole_joint_generic1550
end
end RectangularH3.EvenDivisor
