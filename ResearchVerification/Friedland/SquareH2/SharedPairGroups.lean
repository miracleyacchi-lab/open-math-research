import ResearchVerification.Friedland.SquareH2.GroupChartCover
import ResearchVerification.Friedland.SquareH2.SharedChartExclusion

/-! Multiple actual pair groups on the same original polynomial
parameter family. Rearrange each chart into P plus its private
variables. The local coverage retains the prescribed specialization
of P. This gives a single strict deficit K < sum g(g+1), not the
incorrect requirement K < g(g+1) for every individual group. -/

namespace ResearchVerification.Friedland.SquareH2.SharedPairGroups

open MvPolynomial GroupChartComposition
open scoped BigOperators

variable {P I J L R : Type} {h q N p : ℕ}

abbrev Private0 (c : C0 J h q p) :=
  (Fin q × Fin h) ⊕ KernelPivotChart.Outside c

abbrev Private1 (l : Layout L h q) (e : C1 J l N) :=
  (Σ t : Others l.basis,Coeff l t) ⊕
    (Σ t : Others l.basis,KernelPivotChart.Outside (e t))

abbrev Private2 (l : Layout L h q) (v : C2 I l) :=
  Σ t : L,KernelPivotChart.Outside (v t)

abbrev Private (l : Layout L h q) (w : PivotData I J l p N) :=
  Private0 w.1.2 ⊕ (Private1 l w.2.1.2 ⊕ Private2 l w.2.2.2)

/-- Reassociation only: no new independent parameters are added.
The old summand is exactly the original P, not another copy of P. -/
def rearrange (P : Type) (l : Layout L h q) (w : PivotData I J l p N) :
    Params P l w ≃ P ⊕ Private l w :=
  let c := w.1.2
  let e := w.2.1.2
  let v := w.2.2.2
  let E0 : P0 P c ≃ P ⊕ Private0 c :=
    Equiv.sumAssoc P (Fin q × Fin h) (KernelPivotChart.Outside c)
  let E1 : P1 P l c e ≃ P0 P c ⊕ Private1 l e :=
    Equiv.sumAssoc (P0 P c) (Σ t : Others l.basis,Coeff l t)
      (Σ t : Others l.basis,KernelPivotChart.Outside (e t))
  (E1.sumCongr (Equiv.refl (Private2 l v))).trans
    ((Equiv.sumAssoc (P0 P c) (Private1 l e) (Private2 l v)).trans
      ((E0.sumCongr (Equiv.refl (Private1 l e ⊕ Private2 l v))).trans
        (Equiv.sumAssoc P (Private0 c) (Private1 l e ⊕ Private2 l v))))

theorem rearrange_old (l : Layout L h q) (w : PivotData I J l p N) (a : P) :
    rearrange P l w (oldLift l w a)=Sum.inl a := by
  rfl

theorem old_symm (l : Layout L h q) (w : PivotData I J l p N) (a : P) :
    (rearrange P l w).symm (.inl a)=oldLift l w a := by
  apply (rearrange P l w).injective
  rw [Equiv.apply_symm_apply,rearrange_old]

abbrev Free [Fintype L] (w : GroupChartCover.Pattern L I J N p) :=
  Private w.2.2.1 w.2.2.2

noncomputable instance freeFintype [Fintype L] [Fintype I] [Fintype J]
    (w : GroupChartCover.Pattern L I J N p) : Fintype (Free w) := by
  classical
  exact Fintype.ofFinite _

noncomputable def chart [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (w : GroupChartCover.Pattern L I J N p) :
    SharedChartExclusion.Chart (P ⊕ Free w) (L × (J ⊕ I)) :=
  { den := rename (rearrange P w.2.2.1 w.2.2.2) (GroupChartCover.den A B w)
    num := fun a => rename (rearrange P w.2.2.1 w.2.2.2) (GroupChartCover.num A B w a) }

/-- The one-group budget becomes a private-coordinate budget
after subtracting the exact shared summand. -/
theorem private_card [Fintype P] [Fintype L] [Fintype I] [Fintype J]
    (w : GroupChartCover.Pattern L I J N p) :
    Nat.card (GroupChartCover.Param P w)=Fintype.card P+Fintype.card (Free w) := by
  calc
    _ = Nat.card (P ⊕ Free w) := Nat.card_congr (rearrange P w.2.2.1 w.2.2.2)
    _ = _ := by rw [Nat.card_sum]; simp only [Nat.card_eq_fintype_card]

set_option maxHeartbeats 1000000 in
/-- Actual shared local coverage, with the original specialization
held fixed. The codimension estimate does not depend on its size. -/
theorem covers [Fintype P] [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (x : P → ℂ)
    (y : L → J → ℂ) (z : L → I → ℂ)
    (hg : 2 ≤ Fintype.card L)
    (hN : 2*Fintype.card L-1 ≤ N) (hp : Fintype.card L+1 ≤ p)
    (ha : N ≤ Matrix.rank (fun i j => eval x (A i j)))
    (hb : ∀ mu : ℂ,p ≤ Matrix.rank (fun i j => eval x (B i j)-mu*eval x (A i j)))
    (hi : GroupChartCover.Incident (fun i j => eval x (A i j))
      (fun i j => eval x (B i j)) y z) :
    ∃ (w : GroupChartCover.Pattern L I J N p) (t : Free w → ℂ),
      Fintype.card (Free w)+Fintype.card L*(Fintype.card L+1) ≤
        Fintype.card (L × (J ⊕ I)) ∧
      SharedChartExclusion.Recovers (chart A B w) (Sum.elim x t) (actual y z) := by
  classical
  obtain ⟨w,u,hc,hx,hd,hn⟩ := GroupChartCover.covers_shared A B x y z hg hN hp ha hb hi
  let E := rearrange P w.2.2.1 w.2.2.2
  let t : Free w → ℂ := fun b => u (E.symm (.inr b))
  have H : Sum.elim x t ∘ E=u := by
    funext a
    obtain ⟨b,rfl⟩ := E.symm.surjective a
    cases b with
    | inl b =>
      change Sum.elim x t (E (E.symm (.inl b)))=u (E.symm (.inl b))
      rw [E.apply_symm_apply]
      change x b=u (E.symm (.inl b))
      rw [show E.symm (.inl b)=oldLift w.2.2.1 w.2.2.2 b from
        old_symm w.2.2.1 w.2.2.2 b]
      exact (hx b).symm
    | inr b =>
      change Sum.elim x t (E (E.symm (.inr b)))=u (E.symm (.inr b))
      rw [E.apply_symm_apply]
      rfl
  refine ⟨w,t,?_,?_⟩
  · rw [private_card (P:=P) w] at hc
    rw [Fintype.card_prod,Fintype.card_sum]
    omega
  · constructor
    · simpa only [chart,eval_rename,H,E] using hd
    · intro a
      simpa only [chart,eval_rename,H,E] using hn a

/-- The sharp grouped pair detector on any finite collection of
actual disjoint groups of size >=2, possibly of different sizes
and using different fixed first-plane basis directions. -/
theorem exclusion [Fintype P] [Fintype R] [Fintype I] [Fintype J]
    (L : R → Type) [∀ r,Fintype (L r)]
    (A B : R → I → J → MvPolynomial P ℂ)
    (N p : R → ℕ)
    (hg : ∀ r,2 ≤ Fintype.card (L r))
    (hN : ∀ r,2*Fintype.card (L r)-1 ≤ N r)
    (hp : ∀ r,Fintype.card (L r)+1 ≤ p r)
    (hbudget : Fintype.card P < ∑ r,Fintype.card (L r)*(Fintype.card (L r)+1)) :
    ∃ H : MvPolynomial (Σ r,L r × (J ⊕ I)) ℂ,H ≠ 0 ∧
      ∀ (x : P → ℂ) (y : ∀ r,L r → J → ℂ) (z : ∀ r,L r → I → ℂ),
        (∀ r,N r ≤ Matrix.rank (fun i j => eval x (A r i j))) →
        (∀ r (mu : ℂ),p r ≤ Matrix.rank
          (fun i j => eval x (B r i j)-mu*eval x (A r i j))) →
        (∀ r,GroupChartCover.Incident (fun i j => eval x (A r i j))
          (fun i j => eval x (B r i j)) (y r) (z r)) →
        eval (fun a : Σ r,L r × (J ⊕ I) => actual (y a.1) (z a.1) a.2) H=0 := by
  classical
  let W (r : R) := GroupChartCover.Pattern (L r) I J (N r) (p r)
  let Q (r : R) := L r × (J ⊕ I)
  let F (r : R) (w : W r) := Free w
  let : ∀ r,Finite (W r) := fun r => by
    dsimp only [W,GroupChartCover.Pattern]
    infer_instance
  let : ∀ r (w : W r),Fintype (F r w) := fun _ w => freeFintype w
  obtain ⟨H,hH,hzero⟩ := SharedChartExclusion.exclusion
    (W:=W) (Q:=Q) (Free:=F) (fun r w => chart (A r) (B r) w)
    (fun r => Fintype.card (L r)*(Fintype.card (L r)+1)) hbudget
  refine ⟨H,hH,?_⟩
  intro x y z ha hb hi
  apply hzero x (fun r => actual (y r) (z r))
  intro r
  exact covers (A r) (B r) x (y r) (z r) (hg r) (hN r) (hp r)
    (ha r) (hb r) (hi r)

#print axioms rearrange_old
#print axioms private_card
#print axioms covers
#print axioms exclusion

end ResearchVerification.Friedland.SquareH2.SharedPairGroups
