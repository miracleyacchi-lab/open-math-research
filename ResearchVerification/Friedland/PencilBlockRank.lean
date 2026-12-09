import ResearchVerification.Friedland.SchurRank

/-! Actual block-pencil rank bound from the two-plane incidence proof.
The scalar coefficient matrix is arbitrary. Similarity on its first
index does not change the rank, and an eigenvector splits off one
genuine diagonal block B - mu A. -/

namespace ResearchVerification.Friedland.PencilBlockRank

open Matrix
open scoped BigOperators Matrix Kronecker

variable {I J C : Type} [Fintype I] [Fintype J] [Fintype C]
  [DecidableEq I] [DecidableEq J] [DecidableEq C]

noncomputable def pencil (T : Matrix I I ℂ) (A B : Matrix J C ℂ) :
    Matrix (I × J) (I × C) ℂ := (1 : Matrix I I ℂ) ⊗ₖ B-T ⊗ₖ A

theorem conjugate_eq (T S V : Matrix I I ℂ) (A B : Matrix J C ℂ)
    (hVS : V*S=1) :
    (V ⊗ₖ (1 : Matrix J J ℂ))*pencil T A B*(S ⊗ₖ (1 : Matrix C C ℂ)) =
      pencil (V*T*S) A B := by
  simp only [pencil,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul,hVS]

theorem conjugate_rank (T S V : Matrix I I ℂ) (A B : Matrix J C ℂ)
    (hVS : V*S=1) (hSV : S*V=1) :
    (pencil (V*T*S) A B).rank=(pencil T A B).rank := by
  have le_rank (M U W : Matrix I I ℂ) (h : W*U=1) :
      (pencil (W*M*U) A B).rank ≤ (pencil M A B).rank := by
    rw [← conjugate_eq M U W A B h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  apply le_antisymm (le_rank T S V hVS)
  have H : S*(V*T*S)*V=T := by
    calc
      _ = ((S*V)*T)*(S*V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSV,Matrix.one_mul,Matrix.mul_one]
  have hh := le_rank (V*T*S) V S hSV
  rwa [H] at hh

omit [Fintype I] [Fintype J] [Fintype C] [DecidableEq J] [DecidableEq C] in
theorem reindex_eq {I' : Type} [DecidableEq I'] (e : I' ≃ I)
    (T : Matrix I I ℂ) (A B : Matrix J C ℂ) :
    pencil (T.submatrix e e) A B =
      (pencil T A B).submatrix (e.prodCongr (Equiv.refl J)) (e.prodCongr (Equiv.refl C)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [pencil,Matrix.one_apply,Matrix.submatrix_apply,e.injective.eq_iff]

def splitEquiv (I J : Type) : J ⊕ (I × J) ≃ (Unit ⊕ I) × J where
  toFun
    | .inl j => (.inl (),j)
    | .inr (i,j) => (.inr i,j)
  invFun
    | (.inl _,j) => .inl j
    | (.inr i,j) => .inr (i,j)
  left_inv := by rintro (j|⟨i,j⟩) <;> rfl
  right_inv := by rintro ⟨⟨⟩|i,j⟩ <;> rfl

omit [Fintype J] [DecidableEq J] [DecidableEq C] in
/-- Exact rank increment at an invariant one-dimensional first block. -/
theorem upper_step (T : Matrix (Unit ⊕ I) (Unit ⊕ I) ℂ)
    (A B : Matrix J C ℂ) (mu : ℂ)
    (hmu : T (.inl ()) (.inl ())=mu)
    (hzero : ∀ i : I,T (.inr i) (.inl ())=0) :
    (B-mu • A).rank+(pencil (T.submatrix Sum.inr Sum.inr) A B).rank ≤
      (pencil T A B).rank := by
  let D := T.submatrix Sum.inr Sum.inr
  let U : Matrix J (I × C) ℂ := fun j k => -T (.inl ()) (.inr k.1)*A j k.2
  have H : (pencil T A B).submatrix (splitEquiv I J) (splitEquiv I C) =
      fromBlocks (B-mu • A) U (0 : Matrix (I × J) C ℂ) (pencil D A B) := by
    ext i j
    rcases i with i|⟨k,i⟩ <;> rcases j with j|⟨l,j⟩
    · simp [pencil,splitEquiv,hmu]
    · change (pencil T A B) (.inl (),i) (.inr l,j)=U i (l,j)
      simp [pencil,U]
    · simp [pencil,splitEquiv,hzero]
    · simp [pencil,splitEquiv,Matrix.one_apply,D]
  have hr := SchurRank.upper_rank_ge (B-mu • A) U (pencil D A B)
  rw [← H,Matrix.rank_submatrix] at hr
  exact hr

/-- For an arbitrary scalar q by q matrix T, the block pencil has
rank at least q*p if every nonzero pencil contraction B-mu A has
rank at least p. The proof is induction using an actual eigenvector,
not the assertion that off-diagonal blocks are independent. -/
theorem lower_bound (q p : ℕ) (A B : Matrix J C ℂ)
    (hp : ∀ mu : ℂ,p ≤ (B-mu • A).rank)
    (T : Matrix (Fin q) (Fin q) ℂ) :
    q*p ≤ (pencil T A B).rank := by
  classical
  induction q with
  | zero => simp
  | succ q ih =>
    let F : Module.End ℂ (Fin (q+1) → ℂ) := T.mulVecLin
    obtain ⟨mu,hmu⟩ := Module.End.exists_eigenvalue F
    obtain ⟨v,hv⟩ := hmu.exists_hasEigenvector
    have hEq := hv.apply_eq_smul
    have hv0 : ∃ i,v i ≠ 0 := by
      by_contra! h
      exact hv.2 (funext h)
    obtain ⟨i,hi⟩ := hv0
    let e0 : Unit ⊕ Fin q ≃ Fin (q+1) := Fintype.equivOfCardEq (by
      simp [Nat.add_comm])
    let e := e0.trans (Equiv.swap (e0 (.inl ())) i)
    have he : e (.inl ())=i := by simp [e]
    let T₀ := T.submatrix e e
    let w : Unit ⊕ Fin q → ℂ := fun j => v (e j)
    have hw : w (.inl ()) ≠ 0 := by simpa [w,he] using hi
    have hact (j : Unit ⊕ Fin q) : T₀.mulVec w j=mu*w j := by
      change (∑ k : Unit ⊕ Fin q,T (e j) (e k)*v (e k))=mu*v (e j)
      rw [e.sum_comp (fun k => T (e j) k*v k)]
      exact congrFun hEq (e j)
    let A₀ : Matrix Unit Unit ℂ := fun _ _ => w (.inl ())
    let C₀ : Matrix (Fin q) Unit ℂ := fun j _ => w (.inr j)
    let S : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℂ :=
      fromBlocks A₀ 0 C₀ 1
    have hS : IsUnit S.det := by
      apply isUnit_iff_ne_zero.mpr
      change (fromBlocks A₀ (0 : Matrix Unit (Fin q) ℂ) C₀ (1 : Matrix (Fin q) (Fin q) ℂ)).det ≠ 0
      rw [det_fromBlocks_zero₁₂,det_one,mul_one,det_unique]
      exact hw
    let V := S⁻¹
    have hVS : V*S=1 := Matrix.nonsing_inv_mul S hS
    have hSV : S*V=1 := Matrix.mul_nonsing_inv S hS
    let T' := V*T₀*S
    have hcolS (j : Unit ⊕ Fin q) : S j (.inl ())=w j := by
      cases j <;> rfl
    have hprod (j : Unit ⊕ Fin q) : (T₀*S) j (.inl ())=mu*S j (.inl ()) := by
      rw [Matrix.mul_apply,hcolS]
      simp_rw [hcolS]
      exact hact j
    have hcol (j : Unit ⊕ Fin q) : T' j (.inl ())=mu*(1 : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℂ) j (.inl ()) := by
      change (V*T₀*S) j (.inl ())=_
      rw [Matrix.mul_assoc,Matrix.mul_apply]
      simp_rw [hprod]
      calc
        _ = mu*(∑ k,V j k*S k (.inl ())) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = _ := by rw [← Matrix.mul_apply,hVS]
    have hd : T' (.inl ()) (.inl ())=mu := by simpa using hcol (.inl ())
    have hz (j : Fin q) : T' (.inr j) (.inl ())=0 := by
      simpa [Matrix.one_apply] using hcol (.inr j)
    have H := upper_step T' A B mu hd hz
    have H' := ih (T'.submatrix Sum.inr Sum.inr)
    have hr₀ : (pencil T₀ A B).rank=(pencil T A B).rank := by
      rw [show T₀=T.submatrix e e from rfl,reindex_eq,Matrix.rank_submatrix]
    have hr' : (pencil T' A B).rank=(pencil T A B).rank :=
      (conjugate_rank T₀ S V A B hVS hSV).trans hr₀
    rw [hr'] at H
    have Hmu := hp mu
    rw [Nat.succ_mul]
    omega

#print axioms conjugate_rank
#print axioms upper_step
#print axioms lower_bound

end ResearchVerification.Friedland.PencilBlockRank
