import ResearchVerification.Friedland.PencilBlockRank
import ResearchVerification.Friedland.RankPivotSelection

/-! First pivot stage of the existing sharp pair group incidence
proof (pencil-group-pivot-cover, 2026-12-10, step 2).
The q failed labels are selected from h actual basis labels.
Their actual image-dependence coefficients cost q*h variables;
the leading square pencil has rank at least q*p. Solving that
many coordinates leaves h*m-q*p free coordinates. The old
polynomial parameter family is retained unchanged. -/

namespace ResearchVerification.Friedland.SquareH2.GroupBasisPivot

open MvPolynomial Matrix KernelPivotChart
open scoped BigOperators

variable {P I J : Type} {q h : ℕ}

noncomputable def block (A B : Matrix I J ℂ)
    (e : Fin q ↪ Fin h) (a : Fin q × Fin h → ℂ) :
    Matrix (Fin q × I) (Fin h × J) ℂ :=
  fun r c => (if e r.1 = c.1 then B r.2 c.2 else 0)-a (r.1,c.1)*A r.2 c.2

def basisColumns (e : Fin q ↪ Fin h) : Fin q × J → Fin h × J :=
  fun c => (e c.1,c.2)

/-- Restrict to the actual q selected basis blocks. This is the
genuine square block pencil, not a claim of independent entries. -/
theorem leading_eq (A B : Matrix I J ℂ) (e : Fin q ↪ Fin h)
    (a : Fin q × Fin h → ℂ) :
    (block A B e a).submatrix id (basisColumns e)=
      PencilBlockRank.pencil (fun i j : Fin q => a (i,e j)) A B := by
  classical
  ext r c
  obtain ⟨i,k⟩ := r
  obtain ⟨j,l⟩ := c
  by_cases he : i=j
  · subst j
    simp [block,basisColumns,PencilBlockRank.pencil]
    rfl
  · simp [block,basisColumns,PencilBlockRank.pencil,e.injective.eq_iff,he]
    rfl

theorem block_rank [Fintype I] [Fintype J] (A B : Matrix I J ℂ)
    (e : Fin q ↪ Fin h) (a : Fin q × Fin h → ℂ)
    (p : ℕ) (hp : ∀ mu : ℂ,p ≤ (B-mu • A).rank) :
    q*p ≤ (block A B e a).rank := by
  classical
  calc
    q*p ≤ (PencilBlockRank.pencil (fun i j : Fin q => a (i,e j)) A B).rank :=
      PencilBlockRank.lower_bound q p A B hp (fun i j => a (i,e j))
    _ = ((block A B e a).submatrix id (basisColumns e)).rank := by
      rw [leading_eq]
    _ ≤ (block A B e a).rank := Matrix.rank_submatrix_le _ _ _

/-- The actual failed-label relations are exactly the homogeneous
system to which the selected-minor recovery is applied. -/
theorem kernel_of_relations [Fintype J] (A B : Matrix I J ℂ)
    (e : Fin q ↪ Fin h) (a : Fin q × Fin h → ℂ)
    (Y : Fin h → J → ℂ)
    (hr : ∀ l : Fin q,B.mulVec (Y (e l))=
      fun i => ∑ k : Fin h,a (l,k)*A.mulVec (Y k) i) :
    (block A B e a).mulVec (fun c => Y c.1 c.2)=0 := by
  classical
  funext r
  obtain ⟨l,i⟩ := r
  change (∑ c : Fin h × J,
      ((if e l=c.1 then B i c.2 else 0)-a (l,c.1)*A i c.2)*Y c.1 c.2)=0
  rw [Fintype.sum_prod_type]
  simp only [sub_mul,Finset.sum_sub_distrib]
  have hb : (∑ k : Fin h,∑ j : J,
      (if e l=k then B i j else 0)*Y k j)=B.mulVec (Y (e l)) i := by
    rw [Finset.sum_eq_single (e l)]
    · simp [Matrix.mulVec,dotProduct]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  have ha : (∑ k : Fin h,∑ j : J,a (l,k)*A i j*Y k j)=
      ∑ k : Fin h,a (l,k)*A.mulVec (Y k) i := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
  rw [hb,ha,congrFun (hr l) i,sub_self]

abbrev OldParam (P : Type) (q h : ℕ) := P ⊕ (Fin q × Fin h)

noncomputable def blockPoly (A B : I → J → MvPolynomial P ℂ)
    (e : Fin q ↪ Fin h) (r : Fin q × I) (c : Fin h × J) :
    MvPolynomial (OldParam P q h) ℂ :=
  (if e r.1=c.1 then rename Sum.inl (B r.2 c.2) else 0)-
    X (.inr (r.1,c.1))*rename Sum.inl (A r.2 c.2)

theorem eval_blockPoly (A B : I → J → MvPolynomial P ℂ)
    (e : Fin q ↪ Fin h) (x : P → ℂ) (a : Fin q × Fin h → ℂ) :
    (fun r c => eval (Sum.elim x a) (blockPoly A B e r c))=
      block (fun i j => eval x (A i j)) (fun i j => eval x (B i j)) e a := by
  funext r c
  have H : Sum.elim x a ∘ Sum.inl=x := rfl
  by_cases he : e r.1=c.1 <;>
    simp [blockPoly,block,he,eval_rename,H]

/-- Recover every actual basis y coordinate from the same old
parameters, the q*h failed-label coefficients and the unselected
coordinates. The selected qp coordinates are never counted twice. -/
theorem covers_basis [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ)
    (e : Fin q ↪ Fin h) (x : P → ℂ) (a : Fin q × Fin h → ℂ)
    (Y : Fin h → J → ℂ) (p : ℕ)
    (hp : ∀ mu : ℂ,p ≤ Matrix.rank
      (fun i j => eval x (B i j)-mu*eval x (A i j)))
    (hr : ∀ l : Fin q,
      Matrix.mulVec (fun i j => eval x (B i j)) (Y (e l))=
        fun i => ∑ k : Fin h,a (l,k)*
          Matrix.mulVec (fun i j => eval x (A i j)) (Y k) i) :
    ∃ (r : Fin (q*p) ↪ Fin q × I) (c : Fin (q*p) ↪ Fin h × J),
      let w := pack c (Sum.elim x a) (fun v => Y v.1 v.2)
      eval w (den (blockPoly A B e) r c) ≠ 0 ∧
        ∀ v,eval w (numerator (blockPoly A B e) r c v)=
          eval w (den (blockPoly A B e) r c)*Y v.1 v.2 := by
  classical
  let A₀ : Matrix I J ℂ := fun i j => eval x (A i j)
  let B₀ : Matrix I J ℂ := fun i j => eval x (B i j)
  let M := block A₀ B₀ e a
  let y : Fin h × J → ℂ := fun v => Y v.1 v.2
  have he : (fun r c => eval (Sum.elim x a) (blockPoly A B e r c))=M :=
    eval_blockPoly A B e x a
  have hk : M.mulVec y=0 := kernel_of_relations A₀ B₀ e a Y hr
  have hp' (mu : ℂ) : p ≤ (B₀-mu • A₀).rank := hp mu
  have hm : q*p ≤ M.rank := block_rank A₀ B₀ e a p hp'
  obtain ⟨r,c,hd⟩ := RankPivotSelection.exists_minor M (q*p) hm
  have hker : Matrix.mulVec
      (fun r c => eval (Sum.elim x a) (blockPoly A B e r c)) y=0 := by
    rw [he]
    exact hk
  have hdet : Matrix.det (fun i j : Fin (q*p) =>
      eval (Sum.elim x a) (blockPoly A B e (r i) (c j))) ≠ 0 := by
    change (Matrix.submatrix
      (fun i j => eval (Sum.elim x a) (blockPoly A B e i j)) r c).det ≠ 0
    rw [he]
    exact hd
  obtain ⟨hn,hrec⟩ := KernelPivotChart.numerator_recovers
    (blockPoly A B e) r c (Sum.elim x a) y hker hdet
  exact ⟨r,c,hn,hrec⟩

open scoped Classical in
theorem param_card [Fintype P] [Fintype J] {p : ℕ}
    (c : Fin (q*p) ↪ Fin h × J) :
    Nat.card (Param (OldParam P q h) c)=
      Fintype.card P+q*h+(h*Fintype.card J-q*p) := by
  have H := KernelPivotChart.card_param (P:=OldParam P q h) c
  calc
    Nat.card (Param (OldParam P q h) c) =
        Fintype.card (Param (OldParam P q h) c) := Nat.card_eq_fintype_card
    _ = Fintype.card (OldParam P q h)+(Fintype.card (Fin h × J)-q*p) := by
      exact H
    _ = _ := by simp [OldParam,Fintype.card_sum,Fintype.card_prod]

#print axioms leading_eq
#print axioms block_rank
#print axioms kernel_of_relations
#print axioms covers_basis
#print axioms param_card

end ResearchVerification.Friedland.SquareH2.GroupBasisPivot
