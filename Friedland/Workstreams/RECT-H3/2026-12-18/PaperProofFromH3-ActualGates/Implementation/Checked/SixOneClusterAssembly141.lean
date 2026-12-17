import SixOneClusterCommonLift141

/-! Assemble actual disjoint receiver supports at the collision limit,
then lift the entire rank at the same nonzero slope perturbation. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix Polynomial
noncomputable section
variable {F G : Type*} [Field F] [Fintype G]
variable {Rows Cols : G → Type*} [∀ g,Fintype (Rows g)] [∀ g,Fintype (Cols g)]

def blockRestrict (A : Matrix (Σ g,Rows g) (Σ g,Cols g) F) (g : G) :
    Matrix (Rows g) (Cols g) F :=
  A.submatrix (Sigma.mk g) (Sigma.mk g)

omit [∀ g,Fintype (Rows g)] in
theorem disjoint_receiver_mulVec
    (A : Matrix (Σ g,Rows g) (Σ g,Cols g) F)
    (hd : ∀ g h, g≠h → ∀ (i : Rows g) (j : Cols h),A ⟨g,i⟩ ⟨h,j⟩=0)
    (x : (Σ g,Cols g) → F) (g : G) (i : Rows g) :
    A.mulVec x ⟨g,i⟩ = (blockRestrict A g).mulVec (fun j => x ⟨g,j⟩) i := by
  classical
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single g]
  · rfl
  · intro h _ hg
    apply Finset.sum_eq_zero
    intro j _
    change A ⟨g,i⟩ ⟨h,j⟩ * x ⟨h,j⟩=0
    rw [hd g h hg.symm,zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ g))

omit [∀ g,Fintype (Rows g)] in
theorem disjoint_receiver_surj
    (A : Matrix (Σ g,Rows g) (Σ g,Cols g) F)
    (hd : ∀ g h, g≠h → ∀ (i : Rows g) (j : Cols h),A ⟨g,i⟩ ⟨h,j⟩=0)
    (hs : ∀ g,Function.Surjective (blockRestrict A g).mulVec) :
    Function.Surjective A.mulVec := by
  intro y
  choose x hx using fun g => hs g (fun i => y ⟨g,i⟩)
  refine ⟨fun j => x j.1 j.2,funext fun i => ?_⟩
  obtain ⟨g,i⟩ := i
  rw [disjoint_receiver_mulVec A hd]
  exact congrFun (hx g) i

variable [Infinite F]

theorem cluster_assembly_lift
    (M : Matrix (Σ g,Rows g) (Σ g,Cols g) (Polynomial F))
    (hd : ∀ g h,g≠h → ∀ (i : Rows g) (j : Cols h),(M ⟨g,i⟩ ⟨h,j⟩).eval 0=0)
    (hs : ∀ g,Function.Surjective (blockRestrict (M.map (evalRingHom 0)) g).mulVec)
    (D : Polynomial F) (hD : D.eval 0≠0) :
    ∃ η : F,η≠0 ∧ D.eval η≠0 ∧
      Function.Surjective (M.map (evalRingHom η)).mulVec := by
  have h0 := disjoint_receiver_surj (M.map (evalRingHom 0)) hd hs
  let Ms : Unit → Matrix (Σ g,Rows g) (Σ g,Cols g) (Polynomial F) := fun _ => M
  obtain ⟨η,hη,hd',h⟩ := common_cluster_lift Ms (fun _ => h0) D hD
  exact ⟨η,hη,hd',h ()⟩

/-- Once every polynomial candidate column is expressed in the *actual*
rows at nonzero slope parameter, the same collision witness proves
full rank of the genuine family, not a formal larger row space. -/
theorem cluster_lift_actual
    {T : Type*} [Fintype T]
    (M : Matrix (Σ g,Rows g) (Σ g,Cols g) (Polynomial F))
    (A : F → Matrix (Σ g,Rows g) T F)
    (hd : ∀ g h,g≠h → ∀ (i : Rows g) (j : Cols h),(M ⟨g,i⟩ ⟨h,j⟩).eval 0=0)
    (hs : ∀ g,Function.Surjective (blockRestrict (M.map (evalRingHom 0)) g).mulVec)
    (D : Polynomial F) (hD : D.eval 0≠0)
    (hA : ∀ η : F,η≠0 → D.eval η≠0 →
      ∃ B : Matrix T (Σ g,Cols g) F,A η*B = M.map (evalRingHom η)) :
    ∃ η : F,η≠0 ∧ Function.Surjective (A η).mulVec := by
  obtain ⟨η,hη,hg,hr⟩ := cluster_assembly_lift M hd hs D hD
  obtain ⟨B,hB⟩ := hA η hη hg
  refine ⟨η,hη,fun y => ?_⟩
  obtain ⟨x,hx⟩ := hr y
  exact ⟨B.mulVec x, (Matrix.mulVec_mulVec x _ B).trans (by rwa [hB])⟩

#print axioms disjoint_receiver_surj
#print axioms cluster_assembly_lift
#print axioms cluster_lift_actual
end
end RectangularH3.FirstAxes.SixOne
