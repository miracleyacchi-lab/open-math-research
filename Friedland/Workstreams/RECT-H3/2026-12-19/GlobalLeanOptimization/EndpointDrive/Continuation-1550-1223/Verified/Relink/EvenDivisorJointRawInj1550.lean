import EvenDivisorJointRaw1550
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section
theorem generic_joint_marked_inj1550 {R m B k l q:ℕ}
    (p0:JointRaw1550 m l B k q→ℂ)
    (w0:Fin R→Fin m→PriorCols1550 m q→ℂ) (u:ℕ)
    (hPrior:∀ i,Function.Surjective (jointPriorRaw1550 p0 i).mulVec)
    (hw:∀ j i,(jointPriorRaw1550 p0 i).mulVec (w0 j i)=0)
    (hRank:Function.Injective (jointMarkedRaw1550 p0 w0 u).mulVec) :
    Generic (fun p:JointRaw1550 m l B k q→ℂ =>
      (∀ i,Function.Surjective (jointPriorRaw1550 p i).mulVec) ∧
      ∃ w:Fin R→Fin m→PriorCols1550 m q→ℂ,
        (∀ j i,(jointPriorRaw1550 p i).mulVec (w j i)=0) ∧
        Function.Injective (jointMarkedRaw1550 p w u).mulVec) := by
  classical
  choose C0 hC0 using fun i=>Matrix.mulVec_surjective_iff_exists_right_inverse.mp (hPrior i)
  let wp:=fun j i=>jointCorrect1550 (jointPriorRaw1550 (X:JointRaw1550 m l B k q→MvPolynomial _ ℂ) i)
    ((C0 i).map C) (fun c=>C (w0 j i c))
  let w:=fun (p:JointRaw1550 m l B k q→ℂ) j i=>
    jointCorrect1550 (jointPriorRaw1550 p i) (C0 i) (w0 j i)
  let M:=jointMarkedRaw1550 (X:JointRaw1550 m l B k q→MvPolynomial _ ℂ) wp u
  have hPmap (p:JointRaw1550 m l B k q→ℂ) (i:Fin m):
      (jointPriorRaw1550 (X:JointRaw1550 m l B k q→MvPolynomial _ ℂ) i).map (eval p)=
        jointPriorRaw1550 p i:=by
    rw [jointPriorRaw_map1550]
    congr 1;funext a;simp [Function.comp_apply]
  have hWmap (p:JointRaw1550 m l B k q→ℂ):
      (fun j i c=>eval p (wp j i c))=w p:=by
    funext j i
    unfold wp w
    rw [jointCorrect_map1550,hPmap]
    have hC : ((C0 i).map C).map (eval p)=C0 i:=by
      ext a b;simp [Matrix.map_apply]
    have hV:(eval p)∘(fun c=>C (w0 j i c))=w0 j i:=by
      funext c;simp [Function.comp_apply]
    rw [hC,hV]
  have hMap (p:JointRaw1550 m l B k q→ℂ):M.map (eval p)=jointMarkedRaw1550 p (w p) u:=by
    unfold M
    rw [jointMarkedRaw_map1550,hWmap]
    congr 1;funext a;simp [Function.comp_apply]
  have hw0:w p0=w0:=by
    funext j i
    exact jointCorrect_fixed1550 _ _ _ (hC0 i) (hw j i)
  have hGen:=Contact.generic_injective M ⟨p0,by rw [hMap,hw0];exact hRank⟩
  have hP (i:Fin m):Generic (fun p:JointRaw1550 m l B k q→ℂ=>
      Function.Surjective (jointPriorRaw1550 p i).mulVec):=by
    apply (Contact.generic_surjective
      (jointPriorRaw1550 (X:JointRaw1550 m l B k q→MvPolynomial _ ℂ) i)
      ⟨p0,by rw [hPmap];exact hPrior i⟩).mono
    intro p h
    rwa [hPmap] at h
  exact ((generic_forall hP).and hGen).mono (fun p h=>⟨h.1,w p,
    fun j i=>jointCorrect_kernel1550 _ _ _,by simpa only [hMap] using h.2⟩)
#print axioms generic_joint_marked_inj1550
end
end RectangularH3.EvenDivisor
