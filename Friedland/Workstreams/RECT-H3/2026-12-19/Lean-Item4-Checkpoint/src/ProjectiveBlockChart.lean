import ProjectivePrescribed
import Mathlib.Data.Matrix.Block

/-! One invertible ambient chart for every genuine owner block. The second
factors are their actual coordinate columns, and the quotient maps are
independent frames on these same columns. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K X C : Type*} [Field K] [Fintype X] [Fintype C]
  [DecidableEq X] [DecidableEq C]
  {O D : C → Type*} [∀ j,Fintype (O j)] [∀ j,Fintype (D j)]
  [∀ j,DecidableEq (O j)] [∀ j,DecidableEq (D j)]

def cells (X C : Type*) : (Σ _ : C,X) ≃ X×C :=
  (Equiv.sigmaEquivProd C X).trans (Equiv.prodComm C X)

def labels (e : ∀ j, O j⊕D j ≃ X) : (Σ j,O j⊕D j) ≃ X×C :=
  (Equiv.sigmaCongrRight e).trans (cells X C)

def ownerSel (e : ∀ j, O j⊕D j ≃ X) : (Σ j,O j) ↪ X×C :=
  (show (Σ j,O j) ↪ (Σ j,O j⊕D j) from ⟨fun t => ⟨t.1,.inl t.2⟩,by
    intro a b h
    cases a with
    | mk i a =>
      cases b with
      | mk j b =>
        have hi := congrArg Sigma.fst h
        change i=j at hi
        subst j
        change (@Sigma.mk C (fun i => O i ⊕ D i) i (.inl a)) = ⟨i,.inl b⟩ at h
        have hh := (Sigma.mk.inj_iff.mp h).2
        exact congrArg (Sigma.mk i) (Sum.inl.inj (eq_of_heq hh))⟩).trans (labels e).toEmbedding

variable {A : ∀ j, Matrix X (O j) K}

def blockForward (e : ∀ j, O j⊕D j≃X) (c : ∀ j,Completion (D:=D j) (A j)) :
    Matrix (X×C) (X×C) K :=
  Matrix.reindex (cells X C) (labels e) (blockDiagonal' (fun j => (c j).forward))

def blockBackward (e : ∀ j, O j⊕D j≃X) (c : ∀ j,Completion (D:=D j) (A j)) :
    Matrix (X×C) (X×C) K :=
  Matrix.reindex (labels e) (cells X C) (blockDiagonal' (fun j => (c j).backward))

def blockQuotient (F : ∀ j, Matrix (D j) X K) : Matrix (Σ j,D j) (X×C) K :=
  Matrix.reindex (Equiv.refl _) (cells X C) (blockDiagonal' F)

theorem block_right (e : ∀ j,O j⊕D j≃X) (c : ∀ j,Completion (D:=D j) (A j)) :
    blockForward e c * blockBackward e c = 1 := by
  rw [blockForward,blockBackward,reindex_apply,reindex_apply,submatrix_mul_equiv,
    ← blockDiagonal'_mul]
  simp_rw [(c _).right]
  have he : (fun _ : C => (1 : Matrix X X K)) = 1 := rfl
  rw [he,blockDiagonal'_one,submatrix_one_equiv]

theorem block_left (e : ∀ j,O j⊕D j≃X) (c : ∀ j,Completion (D:=D j) (A j)) :
    blockBackward e c * blockForward e c = 1 := by
  rw [blockForward,blockBackward,reindex_apply,reindex_apply,submatrix_mul_equiv,
    ← blockDiagonal'_mul]
  simp_rw [(c _).left]
  have he : (fun i : C => (1 : Matrix (O i⊕D i) (O i⊕D i) K)) = 1 := rfl
  rw [he,blockDiagonal'_one,submatrix_one_equiv]

omit [Fintype C] in
theorem block_owner (e : ∀ j,O j⊕D j≃X) (c : ∀ j,Completion (D:=D j) (A j))
    (j : C) (o : O j) (z : X×C) :
    blockForward e c z (ownerSel e ⟨j,o⟩) = if z.2=j then A j z.1 o else 0 := by
  change (blockDiagonal' (fun j => (c j).forward)) ⟨z.2,z.1⟩
    ((labels e).symm (labels e ⟨j,.inl o⟩)) = _
  rw [Equiv.symm_apply_apply]
  split
  · rename_i hh
    rcases z with ⟨z,i⟩
    change i=j at hh
    subst i
    exact (blockDiagonal'_apply_eq _ _ _ _).trans ((c j).owner z o)
  · exact blockDiagonal'_apply_ne _ _ _ ‹z.2 ≠ j›

theorem block_eval {T : C → Type*} [∀ j,Fintype (T j)]
    (e : ∀ j,T j≃X) (F : ∀ j,Matrix (D j) (T j) K)
    (s : X×C → K) (j : C) (d : D j) :
    ((Matrix.reindex (Equiv.refl _) ((Equiv.sigmaCongrRight e).trans (cells X C))
      (blockDiagonal' F)) *ᵥ s) ⟨j,d⟩ =
    (F j *ᵥ fun t => s (e j t,j)) d := by
  classical
  let er := (Equiv.sigmaCongrRight e).trans (cells X C)
  rw [Matrix.mulVec_apply_eq_sum,Matrix.mulVec_apply_eq_sum,← er.sum_comp]
  change (∑ z, blockDiagonal' F ⟨j,d⟩ (er.symm (er z)) * s (er z)) =
    ∑ t, F j d t * s (e j t,j)
  simp only [Equiv.symm_apply_apply,Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl (fun t _ => by rw [blockDiagonal'_apply_eq]; rfl)
  · intro i _ hi
    simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm hi)]
  · simp

/-- Full kernel-support equality in the common block chart; every omitted
coordinate is certified zero, even if the other column widths differ. -/
theorem block_kernel_support (e : ∀ j,O j⊕D j≃X) (c : ∀ j,Completion (D:=D j) (A j))
    (F : ∀ j,Matrix (D j) X K) (hF : ∀ j,Function.Surjective (F j).mulVec)
    (hFA : ∀ j,F j*A j=0) (s : X×C→K)
    (h : (blockQuotient F*blockForward e c) *ᵥ s=0) :
    ∀ i, i ∉ Set.range (ownerSel e) → s i=0 := by
  have he : blockQuotient F*blockForward e c =
      Matrix.reindex (Equiv.refl _) (labels e) (blockDiagonal' (fun j => F j*(c j).forward)) := by
    rw [blockQuotient,blockForward,reindex_apply,reindex_apply,submatrix_mul_equiv,
      blockDiagonal'_mul,reindex_apply]
  rw [he] at h
  intro i hi
  obtain ⟨⟨j,v⟩,rfl⟩ := (labels e).surjective i
  cases v with
  | inl o => exact (hi ⟨⟨j,o⟩,rfl⟩).elim
  | inr d =>
    apply (c j).prescribed_kernel (F j) (hF j) (hFA j) (fun t => s (e j t,j)) _ d
    funext d'
    have hp := congrFun h (⟨j,d'⟩ : Σ i,D i)
    rw [show (labels e) = (Equiv.sigmaCongrRight e).trans (cells X C) from rfl,
      block_eval] at hp
    exact hp

#print axioms block_right
#print axioms block_left
#print axioms block_owner
#print axioms block_kernel_support
end
end RectangularH3.Projective
