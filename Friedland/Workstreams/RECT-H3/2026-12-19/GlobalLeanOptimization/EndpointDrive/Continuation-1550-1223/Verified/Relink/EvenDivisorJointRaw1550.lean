import EvenDivisorJointPrior1550
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- Same source and target quotient variables, augmented by actual
earlier receiver quotients. No extra copy of Y or slopes. -/
abbrev JointRaw1550 (m l B k q:ℕ) :=
  MarkedRaw1520 m l B k ⊕ (Fin q × (Fin k × (Fin 2×Fin B)))

def jointG1550 {K:Type*} {m l B k q:ℕ}
    (p:JointRaw1550 m l B k q→K) (g:Fin q):
    Matrix (Fin k) (Fin 2×Fin B) K := fun r hb=>p (.inr (g,r,hb))

/-- At each original i the partial receiving test is formed from the
actual source component of a joint kernel vector. Its prior compensation
coordinates are not additional source weights. -/
def jointTests1550 {K:Type*} [CommRing K] {R m B k l q:ℕ}
    (t:Fin m→K) (ζ:Fin m→Fin l→K) (Y:Matrix (Fin B) (Fin m) K)
    (w:Fin R→Fin m→PriorCols1550 m q→K) (u:ℕ) (P:Matrix (Fin k) (Fin 2×Fin B) K):
    Matrix (PaperTestRows1405 R m) (Fin k×Fin l) K :=
  fun row rx=>markedTestsRing1520 t ζ Y (fun j h=>w j row.2 (.inl h)) u P row rx

theorem jointTests_map1550 {K L:Type*} [CommRing K] [CommRing L]
    {R m B k l q:ℕ} (φ:K→+*L)
    (t:Fin m→K) (ζ:Fin m→Fin l→K) (Y:Matrix (Fin B) (Fin m) K)
    (w:Fin R→Fin m→PriorCols1550 m q→K) (u:ℕ) (P:Matrix (Fin k) (Fin 2×Fin B) K):
    (jointTests1550 t ζ Y w u P).map φ=
      jointTests1550 (φ∘t) (fun i a=>φ (ζ i a)) (Y.map φ) (fun j i c=>φ (w j i c)) u (P.map φ) := by
  ext row rx
  exact congrFun (congrFun (markedTestsRing_map1520 φ t ζ Y (fun j h=>w j row.2 (.inl h)) u P) row) rx

def jointPriorRaw1550 {K:Type*} [CommRing K] {m l B k q:ℕ}
    (p:JointRaw1550 m l B k q→K) (i:Fin m) :=
    priorTest1550 (markedRawT1520 (p∘Sum.inl)) (markedRawY1520 (p∘Sum.inl)) (jointG1550 p) i

theorem jointPriorRaw_map1550 {K L:Type*} [CommRing K] [CommRing L]
    {m l B k q:ℕ} (φ:K→+*L) (p:JointRaw1550 m l B k q→K) (i:Fin m):
    (jointPriorRaw1550 p i).map φ=jointPriorRaw1550 (φ∘p) i := by
  rw [jointPriorRaw1550,priorTest_map1550]
  rfl

def jointMarkedRaw1550 {K:Type*} [CommRing K] {R m B k l q:ℕ}
    (p:JointRaw1550 m l B k q→K) (w:Fin R→Fin m→PriorCols1550 m q→K) (u:ℕ) :=
    jointTests1550 (markedRawT1520 (p∘Sum.inl)) (markedRawZ1520 (p∘Sum.inl))
      (markedRawY1520 (p∘Sum.inl)) w u (markedRawP1520 (p∘Sum.inl))

theorem jointMarkedRaw_map1550 {K L:Type*} [CommRing K] [CommRing L]
    {R m B k l q:ℕ} (φ:K→+*L) (p:JointRaw1550 m l B k q→K)
    (w:Fin R→Fin m→PriorCols1550 m q→K) (u:ℕ) :
    (jointMarkedRaw1550 p w u).map φ=jointMarkedRaw1550 (φ∘p) (fun j i c=>φ (w j i c)) u := by
  rw [jointMarkedRaw1550,jointTests_map1550]
  rfl

/-- Independent selected rows and all previous-partner equations on
one raw frame. Polynomial Cramer correction is performed on the
*stack containing both constraints*, for every actual original i.
At the literal common source the weights agree exactly. -/
theorem generic_joint_marked1550 {R m B k l q:ℕ}
    (p0:JointRaw1550 m l B k q→ℂ)
    (w0:Fin R→Fin m→PriorCols1550 m q→ℂ) (u:ℕ)
    (hPrior:∀ i,Function.Surjective (jointPriorRaw1550 p0 i).mulVec)
    (hw:∀ j i,(jointPriorRaw1550 p0 i).mulVec (w0 j i)=0)
    (hRank:Function.Surjective (jointMarkedRaw1550 p0 w0 u).mulVec) :
    Generic (fun p:JointRaw1550 m l B k q→ℂ =>
      (∀ i,Function.Surjective (jointPriorRaw1550 p i).mulVec) ∧
      ∃ w:Fin R→Fin m→PriorCols1550 m q→ℂ,
        (∀ j i,(jointPriorRaw1550 p i).mulVec (w j i)=0) ∧
        Function.Surjective (jointMarkedRaw1550 p w u).mulVec) := by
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
  have hGen:=Contact.generic_surjective M ⟨p0,by rw [hMap,hw0];exact hRank⟩
  have hP (i:Fin m):Generic (fun p:JointRaw1550 m l B k q→ℂ=>
      Function.Surjective (jointPriorRaw1550 p i).mulVec):=by
    apply (Contact.generic_surjective
      (jointPriorRaw1550 (X:JointRaw1550 m l B k q→MvPolynomial _ ℂ) i)
      ⟨p0,by rw [hPmap];exact hPrior i⟩).mono
    intro p h
    rwa [hPmap] at h
  exact ((generic_forall hP).and hGen).mono (fun p h=>⟨h.1,w p,
    fun j i=>jointCorrect_kernel1550 _ _ _,by simpa only [hMap] using h.2⟩)
#print axioms jointTests_map1550
#print axioms jointPriorRaw_map1550
#print axioms jointMarkedRaw_map1550
#print axioms generic_joint_marked1550
end
end RectangularH3.EvenDivisor
