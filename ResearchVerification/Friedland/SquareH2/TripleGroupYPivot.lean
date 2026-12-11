import ResearchVerification.Friedland.SquareH2.TripleGroupRelations

/-! Simultaneous actual y recovery for the triple outgoing group.
Select one actual relation at each deficient time. The same-y
diagonal is a nonzero contraction and the past-only off-diagonal
blocks are lower triangular. All coefficient parameters are
counted; the saved coordinates pay for every missing z row.

This ports the y part of the original sequential incidence proof.
The final z chart and telescoping rank count are separate modules. -/

namespace ResearchVerification.Friedland.SquareH2.TripleGroupYPivot

open MvPolynomial Matrix TripleGroupRelations
open scoped BigOperators

variable {P I J : Type} {g p : ℕ}

structure Pattern (g p : ℕ) where
  bad : Finset (Fin g)
  k : bad → Fin (p+1)
  ref : ∀ t : bad,Fin (k t).val → Ref g
  omitted : bad → Fin 3

abbrev Coeff (w : Pattern g p) := Σ t : w.bad,Fin (w.k t).val
abbrev OldParam (P : Type) (w : Pattern g p) := P ⊕ Coeff w

def label (w : Pattern g p) : w.bad ↪ Fin g :=
  ⟨Subtype.val,Subtype.val_injective⟩

abbrev Family (P I J : Type) := Fin 3 → I → J → MvPolynomial P ℂ

noncomputable def evalFamily (F : Family P I J) (x : P → ℂ) :
    Fin 3 → Matrix I J ℂ :=
  fun l i j => eval x (F l i j)

noncomputable def block (F : Fin 3 → Matrix I J ℂ) (w : Pattern g p)
    (a : Coeff w → ℂ) : Matrix (w.bad × I) (Fin g × J) ℂ :=
  fun r c => (if c.1=r.1.val then F (w.omitted r.1) r.2 c.2 else 0)-
    ∑ k,if (w.ref r.1 k).1=c.1 then
      a ⟨r.1,k⟩*F (w.ref r.1 k).2 r.2 c.2 else 0

noncomputable def blockPoly (F : Family P I J) (w : Pattern g p)
    (r : w.bad × I) (c : Fin g × J) : MvPolynomial (OldParam P w) ℂ :=
  (if c.1=r.1.val then rename Sum.inl (F (w.omitted r.1) r.2 c.2) else 0)-
    ∑ k,if (w.ref r.1 k).1=c.1 then
      X (.inr ⟨r.1,k⟩)*rename Sum.inl (F (w.ref r.1 k).2 r.2 c.2) else 0

theorem eval_block (F : Family P I J) (w : Pattern g p)
    (x : P → ℂ) (a : Coeff w → ℂ) :
    (fun r c => eval (Sum.elim x a) (blockPoly F w r c))=
      block (evalFamily F x) w a := by
  funext r c
  have H : Sum.elim x a ∘ Sum.inl=x := rfl
  simp only [blockPoly,block,map_sub,map_sum]
  congr 1
  · split_ifs <;> simp [eval_rename,H,evalFamily]
  · apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp [eval_rename,H,evalFamily]

theorem above_zero (F : Fin 3 → Matrix I J ℂ) (w : Pattern g p)
    (a : Coeff w → ℂ)
    (hpast : ∀ t k,(w.ref t k).1 ≤ t.val)
    (t : w.bad) (s : Fin g) (i : I) (j : J) (ht : t.val < s) :
    block F w a (t,i) (s,j)=0 := by
  classical
  have hs : s ≠ t.val := ne_of_gt ht
  have h (k : Fin (w.k t).val) : (w.ref t k).1 ≠ s :=
    fun H => (not_lt_of_ge (H ▸ hpast t k)) ht
  simp [block,hs,h]

theorem diagonal_eq (F : Fin 3 → Matrix I J ℂ) (w : Pattern g p)
    (a : Coeff w → ℂ) (t : w.bad) :
    OrderedBlockPivot.diagonal (block F w a) (label w) t=
      (fun i j => ∑ l,diagonalCoeff t.val (w.ref t) (w.omitted t)
        (fun k => a ⟨t,k⟩) l*F l i j) := by
  classical
  ext i j
  change (if t.val=t.val then F (w.omitted t) i j else 0)-
    (∑ k,if (w.ref t k).1=t.val then
      a ⟨t,k⟩*F (w.ref t k).2 i j else 0)=_
  rw [if_pos rfl]
  simp only [diagonalCoeff,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  have h₁ : (∑ l : Fin 3,(if l=w.omitted t then 1 else 0)*F l i j)=
      F (w.omitted t) i j := by simp [ite_mul]
  rw [h₁]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rcases hk : w.ref t k with ⟨s,l⟩
  by_cases hs : s=t.val
  · subst s
    simp [ite_mul]
  · simp [hs]

/-- The actual row relations give the kernel equation of the
whole block system on the actual original y tuple. -/
theorem kernel [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (w : Pattern g p) (a : Coeff w → ℂ) (y : Fin g → J → ℂ)
    (hr : ∀ t : w.bad,TripleGroupRelations.row F y (t.val,w.omitted t)=
      fun i => ∑ k,a ⟨t,k⟩*TripleGroupRelations.row F y (w.ref t k) i) :
    (block F w a).mulVec (fun c => y c.1 c.2)=0 := by
  classical
  funext r
  obtain ⟨t,i⟩ := r
  change (∑ c : Fin g × J,
    ((if c.1=t.val then F (w.omitted t) i c.2 else 0)-
      ∑ k,if (w.ref t k).1=c.1 then a ⟨t,k⟩*F (w.ref t k).2 i c.2 else 0)*
        y c.1 c.2)=0
  simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  have h₁ : (∑ c : Fin g × J,(if c.1=t.val then F (w.omitted t) i c.2 else 0)*
      y c.1 c.2)=TripleGroupRelations.row F y (t.val,w.omitted t) i := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single t.val]
    · simp [TripleGroupRelations.row,Matrix.mulVec,dotProduct]
    · intro s _ hs
      simp [hs]
    · simp
  rw [h₁,Finset.sum_comm]
  have h₂ (k : Fin (w.k t).val) :
      (∑ c : Fin g × J,(if (w.ref t k).1=c.1 then
        a ⟨t,k⟩*F (w.ref t k).2 i c.2 else 0)*y c.1 c.2)=
        a ⟨t,k⟩*TripleGroupRelations.row F y (w.ref t k) i := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single (w.ref t k).1]
    · simp [TripleGroupRelations.row,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
    · intro s _ hs
      simp [Ne.symm hs]
    · simp
  simp_rw [h₂]
  rw [congrFun (hr t) i,sub_self]

abbrev Rows (I : Type) (w : Pattern g p) :=
  Fin (w.bad.card*p) ↪ w.bad × I
abbrev Cols (J : Type) (w : Pattern g p) :=
  Fin (w.bad.card*p) ↪ Fin g × J
abbrev Params (P : Type) (w : Pattern g p) (c : Cols J w) :=
  KernelPivotChart.Param (OldParam P w) c

def oldLift (w : Pattern g p) (c : Cols J w) (a : P) : Params P w c :=
  .inl (.inl a)

set_option maxHeartbeats 3000000 in
/-- Count chart parameters before introducing a concrete choice-built pattern. -/
private theorem params_card [Fintype P] [Fintype J]
    (w : Pattern g p) (c : Cols J w) :
    Nat.card (Params P w c)=Fintype.card P+
      (∑ t : w.bad,(w.k t).val)+(g*Fintype.card J-w.bad.card*p) := by
  classical
  change Nat.card (OldParam P w ⊕ KernelPivotChart.Outside c)=_
  rw [Nat.card_sum]
  have hOld : Nat.card (OldParam P w)=Fintype.card P+∑ t : w.bad,(w.k t).val := by
    change Nat.card (P ⊕ Coeff w)=_
    rw [Nat.card_sum]
    simp only [Nat.card_eq_fintype_card,Coeff,Fintype.card_sigma,Fintype.card_fin]
  have hOut : Nat.card (KernelPivotChart.Outside c)=g*Fintype.card J-w.bad.card*p := by
    rw [Nat.card_eq_fintype_card]
    have H : Fintype.card (KernelPivotChart.Outside c)=Fintype.card (Fin g × J)-w.bad.card*p := by
      rw [Fintype.card_subtype_compl (fun j : Fin g × J => j ∈ Set.range c)]
      have H' := Fintype.card_congr (Equiv.ofInjective c c.injective)
      rw [Fintype.card_fin] at H'
      rw [← H']
    rw [H,Fintype.card_prod,Fintype.card_fin]
  rw [hOld,hOut]

set_option maxHeartbeats 1500000 in
/-- Recover all y coordinates with their original parameter
specialization fixed. The remaining private parameter count plus
the total missing z rows is at most g*m. -/
theorem covers [Fintype P] [Fintype I] [Fintype J]
    (F : Family P I J) (x : P → ℂ) (y : Fin g → J → ℂ)
    (hP : 2*g+1 ≤ p)
    (hmin : ∀ v : Fin 3 → ℂ,v ≠ 0 → p ≤ Matrix.rank
      (fun i j => ∑ l,v l*eval x (F l i j))) :
    ∃ (w : Pattern g p) (r : Rows I w) (c : Cols J w) (u : Params P w c → ℂ),
      (∀ a : P,u (oldLift w c a)=x a) ∧
      Nat.card (Params P w c)+(∑ t : Fin g,stepLoss (evalFamily F x) y t) ≤
        Fintype.card P+g*Fintype.card J ∧
      eval u (KernelPivotChart.den (blockPoly F w) r c) ≠ 0 ∧
      ∀ j k,eval u (KernelPivotChart.numerator (blockPoly F w) r c (j,k))=
        eval u (KernelPivotChart.den (blockPoly F w) r c)*y j k := by
  classical
  let T := Finset.univ.filter (fun t : Fin g => 0 < stepLoss (evalFamily F x) y t)
  have ht (t : T) : 0 < stepLoss (evalFamily F x) y t.val :=
    (Finset.mem_filter.mp t.property).2
  let D (t : T) := Classical.choice (exists_relation (evalFamily F x) y t.val (ht t))
  have hk (t : T) : (D t).k ≤ p := by
    have H := (D t).cost
    omega
  let w : Pattern g p := {
    bad := T
    k := fun t => ⟨(D t).k,Nat.lt_succ_of_le (hk t)⟩
    ref := fun t => (D t).ref
    omitted := fun t => (D t).omitted }
  let a : Coeff w → ℂ := fun t => (D t.1).a t.2
  let x₁ := Sum.elim x a
  let M := block (evalFamily F x) w a
  have hM : (fun r c => eval x₁ (blockPoly F w r c))=M :=
    eval_block F w x a
  have hker : M.mulVec (fun c => y c.1 c.2)=0 :=
    kernel _ w a y (fun t => (D t).eq_row)
  have hz : ∀ t s i j,label w t < s → M (t,i) (s,j)=0 :=
    above_zero _ w a (fun t => (D t).past)
  have hd (t : w.bad) : p ≤ (OrderedBlockPivot.diagonal M (label w) t).rank := by
    change p ≤ (OrderedBlockPivot.diagonal (block (evalFamily F x) w a) (label w) t).rank
    rw [diagonal_eq]
    exact hmin _ (diagonal_nonzero t.val (w.ref t) (w.omitted t)
      (fun k => a ⟨t,k⟩) (D t).not_omitted)
  have hRank : w.bad.card*p ≤ M.rank := by
    simpa only [Fintype.card_coe] using OrderedBlockPivot.rank_bound M (label w) hz hd
  obtain ⟨r,c,hdet⟩ := RankPivotSelection.exists_minor M (w.bad.card*p) hRank
  have hK : Matrix.mulVec (fun i j => eval x₁ (blockPoly F w i j))
      (fun c => y c.1 c.2)=0 := by
    rw [hM]
    exact hker
  have hdet' : Matrix.det (fun i j : Fin (w.bad.card*p) =>
      eval x₁ (blockPoly F w (r i) (c j))) ≠ 0 := by
    let A : Matrix (w.bad × I) (Fin g × J) ℂ :=
      fun i j => eval x₁ (blockPoly F w i j)
    have hA : A=M := hM
    change (A.submatrix r c).det ≠ 0
    rw [hA]
    exact hdet
  obtain ⟨hD,hNum⟩ := KernelPivotChart.numerator_recovers
    (blockPoly F w) r c x₁ (fun c => y c.1 c.2) hK hdet'
  let u := KernelPivotChart.pack c x₁ (fun c => y c.1 c.2)
  refine ⟨w,r,c,u,fun _ => rfl,?_,hD,fun j k => hNum (j,k)⟩
  have hcard := params_card (P:=P) w c
  have hsum : (∑ t : w.bad,((w.k t).val+stepLoss (evalFamily F x) y t.val)) ≤
      w.bad.card*p := by
    have H : (∑ t : w.bad,((w.k t).val+stepLoss (evalFamily F x) y t.val)) ≤
        ∑ _t : w.bad,p := by
      apply Finset.sum_le_sum
      intro t _
      have H := (D t).cost
      exact H.trans hP
    simpa using H
  have hLoss : (∑ t : w.bad,stepLoss (evalFamily F x) y t.val)=
      ∑ t : Fin g,stepLoss (evalFamily F x) y t := by
    change (∑ t : T,stepLoss (evalFamily F x) y t.val)=_
    rw [Finset.sum_coe_sort T (fun t => stepLoss (evalFamily F x) y t)]
    apply Finset.sum_subset (Finset.subset_univ _) 
    intro t _ ht
    have H : ¬0 < stepLoss (evalFamily F x) y t := by
      intro H
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
    omega
  have hWidth : w.bad.card*p ≤ g*Fintype.card J := by
    have H := hRank.trans M.rank_le_card_width
    simpa only [Fintype.card_prod,Fintype.card_fin] using H
  rw [hcard,← hLoss]
  rw [Finset.sum_add_distrib] at hsum
  omega

#print axioms eval_block
#print axioms diagonal_eq
#print axioms kernel
#print axioms covers

end ResearchVerification.Friedland.SquareH2.TripleGroupYPivot
