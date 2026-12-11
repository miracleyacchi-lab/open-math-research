import ResearchVerification.Friedland.SquareH2.TripleGroupZPivot
import ResearchVerification.Friedland.SquareH2.SharedChartExclusion

/-! Full finite local chart candidate for the actual three-plane
outgoing group, with the original tensor specialization fixed.
The y-pivot budget pays for every missing z row. The exact final
rank sum then gives private codimension g(g+2).

No statement that arbitrary row entries are independently chosen
is used. Only actual relations and selected nonsingular minors
are included in the finite pattern. -/

namespace ResearchVerification.Friedland.SquareH2.TripleGroupChartCover

open MvPolynomial Matrix
open TripleGroupYPivot TripleGroupZRank
open scoped BigOperators

variable {P I J : Type} {g p : ℕ}

abbrev RankProfile (g : ℕ) := Fin g → Fin (g+3)
abbrev ZRank (k : RankProfile g) := fun i => (k i).val

abbrev Pattern (I J : Type) (g p : ℕ) :=
  Σ w : TripleGroupYPivot.Pattern g p,
    Rows I w × Cols J w ×
      (Σ k : RankProfile g,
        TripleGroupZPivot.RowPivot (ZRank k) × TripleGroupZPivot.ColPivot I (ZRank k))

noncomputable instance yPatternFintype : Fintype (TripleGroupYPivot.Pattern g p) := by
  classical
  let f (w : TripleGroupYPivot.Pattern g p) :
      Σ T : Finset (Fin g),Σ k : T → Fin (p+1),
        (∀ t : T,Fin (k t).val → TripleGroupRelations.Ref g) × (T → Fin 3) :=
    ⟨w.bad,w.k,w.ref,w.omitted⟩
  have hf : Function.Injective f := by
    intro a b h
    cases a
    cases b
    simp only [f,Sigma.mk.injEq] at h
    aesop
  let : Finite (TripleGroupYPivot.Pattern g p) := Finite.of_injective f hf
  exact Fintype.ofFinite _

abbrev YParam (P : Type) (w : Pattern I J g p) :=
  TripleGroupYPivot.Params P w.1 w.2.2.1

abbrev Param (P : Type) (w : Pattern I J g p) :=
  TripleGroupZPivot.Params (YParam P w) w.2.2.2.2.2

abbrev Free (w : Pattern I J g p) :=
  Coeff w.1 ⊕ (KernelPivotChart.Outside w.2.2.1 ⊕
    (Σ t : Fin g,KernelPivotChart.Outside (w.2.2.2.2.2 t)))

noncomputable instance freeFintype [Fintype I] [Fintype J] (w : Pattern I J g p) :
    Fintype (Free w) := by
  classical
  exact Fintype.ofFinite _

def rearrange (P : Type) (w : Pattern I J g p) :
    Param P w ≃ P ⊕ Free w :=
  let U := Coeff w.1
  let V := KernelPivotChart.Outside w.2.2.1
  let W := Σ t : Fin g,KernelPivotChart.Outside (w.2.2.2.2.2 t)
  (Equiv.sumAssoc (P ⊕ U) V W).trans (Equiv.sumAssoc P U (V ⊕ W))

def old (w : Pattern I J g p) (a : P) : Param P w :=
  .inl (TripleGroupYPivot.oldLift w.1 w.2.2.1 a)

theorem old_symm (w : Pattern I J g p) (a : P) :
    (rearrange P w).symm (.inl a)=old w a := rfl

noncomputable def lifted (F : Family P I J) (w : Pattern I J g p) :
    Family (YParam P w) I J :=
  fun l i j => rename (TripleGroupYPivot.oldLift w.1 w.2.2.1) (F l i j)

noncomputable def yDen (F : Family P I J) (w : Pattern I J g p) :
    MvPolynomial (YParam P w) ℂ :=
  KernelPivotChart.den (blockPoly F w.1) w.2.1 w.2.2.1

noncomputable def yNum [Fintype J] (F : Family P I J) (w : Pattern I J g p)
    (i : Fin g) (j : J) : MvPolynomial (YParam P w) ℂ :=
  KernelPivotChart.numerator (blockPoly F w.1) w.2.1 w.2.2.1 (i,j)

noncomputable def den [Fintype J] (F : Family P I J) (w : Pattern I J g p) :
    MvPolynomial (Param P w) ℂ :=
  TripleGroupZPivot.den (lifted F w) (yDen F w) (yNum F w)
    w.2.2.2.2.1 w.2.2.2.2.2

noncomputable def num [Fintype I] [Fintype J] (F : Family P I J)
    (w : Pattern I J g p) (a : Fin g × (J ⊕ I)) :
    MvPolynomial (Param P w) ℂ :=
  a.2.elim
    (fun j => TripleGroupZPivot.yNum (lifted F w) (yNum F w)
      w.2.2.2.2.1 w.2.2.2.2.2 a.1 j)
    (fun i => TripleGroupZPivot.zNum (lifted F w) (yDen F w) (yNum F w)
      w.2.2.2.2.1 w.2.2.2.2.2 a.1 i)

noncomputable def chart [Fintype I] [Fintype J] (F : Family P I J)
    (w : Pattern I J g p) :
    SharedChartExclusion.Chart (P ⊕ Free w) (Fin g × (J ⊕ I)) :=
  { den := rename (rearrange P w) (den F w)
    num := fun a => rename (rearrange P w) (num F w a) }

def actual (y : Fin g → J → ℂ) (z : Fin g → I → ℂ)
    (a : Fin g × (J ⊕ I)) : ℂ := a.2.elim (y a.1) (z a.1)

theorem card_rearrange [Fintype P] [Fintype I] [Fintype J]
    (w : Pattern I J g p) :
    Nat.card (Param P w)=Fintype.card P+Fintype.card (Free w) := by
  calc
    _ = Nat.card (P ⊕ Free w) := Nat.card_congr (rearrange P w)
    _ = _ := by rw [Nat.card_sum]; simp only [Nat.card_eq_fintype_card]

set_option maxHeartbeats 2000000 in
/-- Recover the whole original triple group with its common
parameter value fixed and the sharp private codimension. -/
theorem covers [Fintype P] [Fintype I] [Fintype J]
    (F : Family P I J) (x : P → ℂ)
    (y : Fin g → J → ℂ) (z : Fin g → I → ℂ)
    (hp : 2*g+1 ≤ p)
    (hmin : ∀ v : Fin 3 → ℂ,v ≠ 0 → p ≤ Matrix.rank
      (fun i j => ∑ l,v l*eval x (F l i j)))
    (hi : TripleGroupZPivot.Incident (evalFamily F x) y z) :
    ∃ (w : Pattern I J g p) (v : Free w → ℂ),
      Fintype.card (Free w)+g*(g+2) ≤ Fintype.card (Fin g × (J ⊕ I)) ∧
      SharedChartExclusion.Recovers (chart F w) (Sum.elim x v) (actual y z) := by
  classical
  obtain ⟨w,r,c,u,hx,hcost,hD,hY⟩ := TripleGroupYPivot.covers F x y hp hmin
  let F₁ : Family (TripleGroupYPivot.Params P w c) I J :=
    fun l i j => rename (TripleGroupYPivot.oldLift w c) (F l i j)
  let D := KernelPivotChart.den (blockPoly F w) r c
  let Y (i : Fin g) (j : J) :=
    KernelPivotChart.numerator (blockPoly F w) r c (i,j)
  have hF₁ : evalFamily F₁ u=evalFamily F x := by
    funext l i j
    have H : u ∘ TripleGroupYPivot.oldLift w c=x := funext hx
    simp only [evalFamily,F₁,eval_rename,H]
  let k : RankProfile g := fun i =>
    ⟨(finalRows (evalFamily F x) y i).rank,by
      have H := (finalRows (evalFamily F x) y i).rank_le_card_height
      simp only [Row,Fintype.card_sum,Fintype.card_fin] at H
      omega⟩
  have hk (i : Fin g) : (ZRank k) i ≤ (finalRows (evalFamily F₁ u) y i).rank := by
    rw [hF₁]
  have hi₁ : TripleGroupZPivot.Incident (evalFamily F₁ u) y z := by
    rwa [hF₁]
  obtain ⟨rZ,cZ,hD₂,hY₂,hZ₂⟩ :=
    TripleGroupZPivot.covers F₁ D Y u y z hD hY (ZRank k) hk hi₁
  let W : Pattern I J g p := ⟨w,r,c,⟨k,rZ,cZ⟩⟩
  let t : Param P W → ℂ := ParallelAffinePivot.pack cZ u z
  have ht (a : P) : t (old W a)=x a := hx a
  have hD' : eval t (den F W) ≠ 0 := hD₂
  have hN' (a : Fin g × (J ⊕ I)) :
      eval t (num F W a)=eval t (den F W)*actual y z a := by
    rcases a with ⟨i,j|j⟩
    · exact hY₂ i j
    · exact hZ₂ i j
  let E := rearrange P W
  let v : Free W → ℂ := fun a => t (E.symm (.inr a))
  have he : Sum.elim x v ∘ E=t := by
    funext a
    obtain ⟨b,rfl⟩ := E.symm.surjective a
    cases b with
    | inl b =>
      change Sum.elim x v (E (E.symm (.inl b)))=t (E.symm (.inl b))
      rw [E.apply_symm_apply]
      change x b=t (E.symm (.inl b))
      rw [show E.symm (.inl b)=old W b from old_symm W b]
      exact (ht b).symm
    | inr b =>
      change Sum.elim x v (E (E.symm (.inr b)))=t (E.symm (.inr b))
      rw [E.apply_symm_apply]
      rfl
  refine ⟨W,v,?_,?_⟩
  · have hZ : Nat.card (Param P W)=
        Nat.card (TripleGroupYPivot.Params P w c)+
          ∑ i : Fin g,(Fintype.card I-(k i).val) := by
      have H := TripleGroupZPivot.param_card (P:=YParam P W) cZ
      simpa only [← Nat.card_eq_fintype_card] using H
    have hsum : (∑ i : Fin g,(Fintype.card I-(k i).val))+
        (∑ i : Fin g,(k i).val)=g*Fintype.card I := by
      rw [← Finset.sum_add_distrib]
      have H (i : Fin g) : Fintype.card I-(k i).val+(k i).val=Fintype.card I :=
        Nat.sub_add_cancel (finalRows (evalFamily F x) y i).rank_le_card_width
      simp only [H,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rfl
    have hl := total_loss (evalFamily F x) y
    change (∑ t : Fin g,TripleGroupRelations.stepLoss (evalFamily F x) y t)+
      (∑ i : Fin g,(k i).val)=g*(g+2) at hl
    have hc := card_rearrange (P:=P) W
    have hcard : Fintype.card (Fin g × (J ⊕ I)) =
        g*(Fintype.card J+Fintype.card I) := by
      simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    rw [hcard,Nat.mul_add g (Fintype.card J) (Fintype.card I)]
    omega
  · constructor
    · simpa only [chart,eval_rename,he,E] using hD'
    · intro a
      simpa only [chart,eval_rename,he,E] using hN' a

/-- All actual disjoint triple groups use the same original tensor
parameters. Their sharp private codimensions add, as required
by the original grouped schedule. -/
theorem shared_exclusion {R : Type} [Fintype R] [Fintype P] [Fintype I] [Fintype J]
    (g p : R → ℕ) (F : R → Family P I J)
    (hp : ∀ r,2*g r+1 ≤ p r)
    (hb : Fintype.card P < ∑ r,g r*(g r+2)) :
    ∃ H : MvPolynomial (Σ r,Fin (g r) × (J ⊕ I)) ℂ,H ≠ 0 ∧
      ∀ (x : P → ℂ) (y : ∀ r,Fin (g r) → J → ℂ) (z : ∀ r,Fin (g r) → I → ℂ),
        (∀ r (a : Fin 3 → ℂ),a ≠ 0 → p r ≤ Matrix.rank
          (fun i j => ∑ l,a l*eval x (F r l i j))) →
        (∀ r,TripleGroupZPivot.Incident (evalFamily (F r) x) (y r) (z r)) →
        eval (fun a : Σ r,Fin (g r) × (J ⊕ I) => actual (y a.1) (z a.1) a.2) H=0 := by
  classical
  let W (r : R) := Pattern I J (g r) (p r)
  let Q (r : R) := Fin (g r) × (J ⊕ I)
  let V (r : R) (w : W r) := Free w
  let : ∀ r,Finite (W r) := fun r => by
    dsimp only [W,Pattern]
    infer_instance
  let : ∀ r (w : W r),Fintype (V r w) := fun _ w => freeFintype w
  obtain ⟨H,hH,hzero⟩ := SharedChartExclusion.exclusion
    (W:=W) (Q:=Q) (Free:=V) (fun r w => chart (F r) w)
    (fun r => g r*(g r+2)) hb
  refine ⟨H,hH,?_⟩
  intro x y z hm hi
  apply hzero x (fun r => actual (y r) (z r))
  intro r
  exact covers (F r) x (y r) (z r) (hp r) (hm r) (hi r)

#print axioms old_symm
#print axioms covers
#print axioms shared_exclusion

end ResearchVerification.Friedland.SquareH2.TripleGroupChartCover
