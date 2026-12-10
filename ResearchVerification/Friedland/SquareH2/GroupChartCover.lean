import ResearchVerification.Friedland.SquareH2.GroupLayoutSelection
import ResearchVerification.Friedland.RationalIncidence

/-! Complete finite chart interface for one actual sharp coupled
pair group. Its private parameter cost is at most
g(m+n)-g(g+1). The original family variables occur only once.
The last theorem excludes one group when the old parameter
dimension is strictly smaller than g(g+1); combining disjoint
groups on a shared tensor domain is the next assembly interface. -/

namespace ResearchVerification.Friedland.SquareH2.GroupChartCover

open MvPolynomial Matrix GroupChartComposition
open scoped BigOperators

variable {P I J L : Type} {h q N p : ℕ}

open scoped Classical in
theorem sum_ite_card {T : Type} [Fintype T] (F : T → Prop) [DecidablePred F] (a b : ℕ) :
    (∑ t : T,if F t then a else b)=
      Nat.card {t : T // F t}*a+
        (Fintype.card T-Nat.card {t : T // F t})*b := by
  classical
  let S := Finset.univ.filter F
  let E : (S : Type) ≃ {t : T // F t} := {
    toFun := fun t => ⟨t.val,(Finset.mem_filter.mp t.property).2⟩
    invFun := fun t => ⟨t.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hc : S.card=Nat.card {t : T // F t} := by
    calc
      S.card=Nat.card (S : Type) := by simp [Nat.card_eq_fintype_card]
      _ = _ := Nat.card_congr E
  have hsum := Finset.card_filter_add_card_filter_not (s:=Finset.univ) F
  change S.card+(Finset.univ.filter (fun t => ¬ F t)).card=Fintype.card T at hsum
  have hcomp : (Finset.univ.filter (fun t => ¬ F t)).card=
      Fintype.card T-Nat.card {t : T // F t} := by omega
  rw [Finset.sum_ite]
  simp only [Finset.sum_const,nsmul_eq_mul]
  change S.card*a+(Finset.univ.filter (fun t => ¬ F t)).card*b=_
  rw [hc,hcomp]

open scoped Classical in
theorem others_card [Fintype L] (l : Layout L h q) :
    Fintype.card (Others l.basis)=Fintype.card L-h :=
  MultiRadialFiniteCover.outside_card l.basis

open scoped Classical in
theorem coeff_card [Fintype L] (l : Layout L h q)
    (hf : Nat.card {r : Others l.basis // r.val ∈ l.failed}=l.failed.card-q) :
    (∑ r : Others l.basis,Fintype.card (Coeff l r))=
      (l.failed.card-q)*q+(Fintype.card L-h-(l.failed.card-q))*h := by
  classical
  have H (r : Others l.basis) : Fintype.card (Coeff l r)=
      if r.val ∈ l.failed then q else h := by
    change Fintype.card (Fin (coeffCount l r))=_
    rw [Fintype.card_fin]
    by_cases hr : r.val ∈ l.failed <;> simp [coeffCount,hr]
  calc
    _ = ∑ r : Others l.basis,if r.val ∈ l.failed then q else h :=
      Finset.sum_congr rfl (fun r _ => H r)
    _ = _ := by
      have hh := sum_ite_card (fun r : Others l.basis => r.val ∈ l.failed) q h
      rw [hf,others_card] at hh
      exact hh

open scoped Classical in
theorem z_card [Fintype L] [Fintype I] (l : Layout L h q) :
    (∑ r : L,(Fintype.card I-GroupZPivot.count (h:=h) l.failed r))=
      l.failed.card*(Fintype.card I-h)+
        (Fintype.card L-l.failed.card)*(Fintype.card I-(h+1)) := by
  classical
  have H (r : L) : Fintype.card I-GroupZPivot.count (h:=h) l.failed r=
      if r ∈ l.failed then Fintype.card I-h else Fintype.card I-(h+1) := by
    by_cases hr : r ∈ l.failed <;> simp [GroupZPivot.count,hr]
  have hc : Nat.card {r : L // r ∈ l.failed}=l.failed.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  calc
    _ = ∑ r : L,if r ∈ l.failed then Fintype.card I-h else Fintype.card I-(h+1) :=
      Finset.sum_congr rfl (fun r _ => H r)
    _ = _ := by
      have hh := sum_ite_card (fun r : L => r ∈ l.failed)
        (Fintype.card I-h) (Fintype.card I-(h+1))
      rw [hc] at hh
      exact hh

set_option maxHeartbeats 1500000 in
open scoped Classical in
theorem param_card [Fintype P] [Fintype L] [Fintype I] [Fintype J]
    (l : Layout L h q) (w : PivotData I J l p N)
    (hf : Nat.card {r : Others l.basis // r.val ∈ l.failed}=l.failed.card-q) :
    Nat.card (Params P l w)=GroupParameterBudget.cost (Fintype.card P)
      (Fintype.card L) (Fintype.card J) (Fintype.card I) N p h q l.failed.card := by
  classical
  have h0 := GroupBasisPivot.param_card (P:=P) w.1.2
  have h1 := GroupNonbasisPivot.param_card (P:=P0 P w.1.2) (K:=Coeff l) w.2.1.2
  have h2 := GroupZPivot.param_card (P:=P1 P l w.1.2 w.2.1.2) l.failed w.2.2.2
  have H0 : Nat.card (P0 P w.1.2)=Fintype.card P+q*h+
      (h*Fintype.card J-q*p) := h0
  have H1 : Nat.card (P1 P l w.1.2 w.2.1.2)=
      Nat.card (P0 P w.1.2)+(∑ r : Others l.basis,Fintype.card (Coeff l r))+
        Fintype.card (Others l.basis)*(Fintype.card J-N) := by
    simpa only [← Nat.card_eq_fintype_card] using h1
  have H2 : Nat.card (Params P l w)=
      Nat.card (P1 P l w.1.2 w.2.1.2)+
        ∑ r : L,(Fintype.card I-GroupZPivot.count (h:=h) l.failed r) := by
    simpa only [← Nat.card_eq_fintype_card] using h2
  rw [H2,H1,H0,coeff_card l hf,z_card l,others_card]
  unfold GroupParameterBudget.cost
  ring

noncomputable instance layoutFintype [Fintype L] : Fintype (Layout L h q) := by
  classical
  let f (l : Layout L h q) := (l.basis,l.failedBasis,l.failed)
  have hf : Function.Injective f := by
    intro a b H
    cases a
    cases b
    simp only [f,Prod.mk.injEq] at H
    obtain ⟨rfl,rfl,rfl⟩ := H
    rfl
  let : Finite (Layout L h q) := Finite.of_injective f hf
  exact Fintype.ofFinite _

abbrev Pattern (L I J : Type) [Fintype L] (N p : ℕ) :=
  Σ h : Fin (Fintype.card L+1),Σ q : Fin (Fintype.card L+1),
    Σ l : Layout L h.val q.val,PivotData I J l p N

abbrev Param (P : Type) [Fintype L] (w : Pattern L I J N p) :=
  Params P w.2.2.1 w.2.2.2

noncomputable instance paramFintype [Fintype P] [Fintype L] [Fintype J] [Fintype I]
    (w : Pattern L I J N p) : Fintype (Param P w) := by
  classical
  exact Fintype.ofFinite _

noncomputable def den [Fintype L] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (w : Pattern L I J N p) :
    MvPolynomial (Param P w) ℂ :=
  finalDen A B w.2.2.1 w.2.2.2

noncomputable def num [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (w : Pattern L I J N p)
    (v : L × (J ⊕ I)) : MvPolynomial (Param P w) ℂ :=
  finalNum A B w.2.2.1 w.2.2.2 v

/-- The literal coupled equations on all pairs of labels. -/
def Incident [Fintype I] [Fintype J] (A B : Matrix I J ℂ)
    (y : L → J → ℂ) (z : L → I → ℂ) : Prop :=
  (∀ i j,dotProduct (A.mulVec (y i)) (z j)=0) ∧
    (∀ i,dotProduct (B.mulVec (y i)) (z i)=0)

set_option maxHeartbeats 2000000 in
/-- Actual group coverage, including the finite choice of every
basis label and minor and the exact parameter bound. -/
theorem covers_shared [Fintype P] [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (x : P → ℂ)
    (y : L → J → ℂ) (z : L → I → ℂ)
    (hg : 2 ≤ Fintype.card L)
    (hN : 2*Fintype.card L-1 ≤ N) (hp : Fintype.card L+1 ≤ p)
    (ha : N ≤ Matrix.rank (fun i j => eval x (A i j)))
    (hb : ∀ mu : ℂ,p ≤ Matrix.rank (fun i j => eval x (B i j)-mu*eval x (A i j)))
    (hi : Incident (fun i j => eval x (A i j)) (fun i j => eval x (B i j)) y z) :
    ∃ (w : Pattern L I J N p) (u : Param P w → ℂ),
      Nat.card (Param P w)+Fintype.card L*(Fintype.card L+1) ≤
        Fintype.card P+Fintype.card L*(Fintype.card J+Fintype.card I) ∧
      (∀ t : P,u (GroupChartComposition.oldLift w.2.2.1 w.2.2.2 t)=x t) ∧
      eval u (den A B w) ≠ 0 ∧
        ∀ v,eval u (num A B w v)=eval u (den A B w)*actual y z v := by
  classical
  let A₀ : Matrix I J ℂ := fun i j => eval x (A i j)
  let B₀ : Matrix I J ℂ := fun i j => eval x (B i j)
  obtain ⟨s⟩ := GroupLayoutSelection.exists_witness A₀ B₀ y
  obtain ⟨w,u,hX,hD,hnum⟩ := GroupChartComposition.covers_shared A B s.layout x s.a s.b y z
    ha hb s.relation s.nonbasis s.indep s.good
    (fun i j => hi.1 (s.layout.basis i) j) hi.2
  let W : Pattern L I J N p :=
    ⟨⟨s.h,Nat.lt_succ_of_le s.hBound⟩,
      ⟨s.q,Nat.lt_succ_of_le (s.qBound.trans s.hBound)⟩,s.layout,w⟩
  refine ⟨W,u,?_,hX,hD,hnum⟩
  change Nat.card (Params P s.layout w)+_ ≤ _
  rw [param_card s.layout w s.outsideFailed]
  have hNm : N ≤ Fintype.card J := ha.trans (Matrix.rank_le_card_width A₀)
  have hNn : N ≤ Fintype.card I := ha.trans (Matrix.rank_le_card_height A₀)
  have hpm : p ≤ Fintype.card J := (hb 0).trans (Matrix.rank_le_card_width _)
  have hfail : s.layout.failed.card-s.q ≤ Fintype.card L-s.h := by
    have H : Nat.card {r : Others s.layout.basis // r.val ∈ s.layout.failed} ≤
        Nat.card (Others s.layout.basis) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [s.outsideFailed,Nat.card_eq_fintype_card,others_card] at H
    exact H
  exact GroupParameterBudget.cost_bound _ _ _ _ _ _ _ _ _ hg s.hBound s.qBound
    s.qFailed (Finset.card_le_univ _) hfail hN hNm hNn hp hpm

theorem covers [Fintype P] [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (x : P → ℂ)
    (y : L → J → ℂ) (z : L → I → ℂ)
    (hg : 2 ≤ Fintype.card L)
    (hN : 2*Fintype.card L-1 ≤ N) (hp : Fintype.card L+1 ≤ p)
    (ha : N ≤ Matrix.rank (fun i j => eval x (A i j)))
    (hb : ∀ mu : ℂ,p ≤ Matrix.rank (fun i j => eval x (B i j)-mu*eval x (A i j)))
    (hi : Incident (fun i j => eval x (A i j)) (fun i j => eval x (B i j)) y z) :
    ∃ (w : Pattern L I J N p) (u : Param P w → ℂ),
      Nat.card (Param P w)+Fintype.card L*(Fintype.card L+1) ≤
        Fintype.card P+Fintype.card L*(Fintype.card J+Fintype.card I) ∧
      eval u (den A B w) ≠ 0 ∧
        ∀ v,eval u (num A B w v)=eval u (den A B w)*actual y z v := by
  obtain ⟨w,u,hc,_,hD,hn⟩ := covers_shared A B x y z hg hN hp ha hb hi
  exact ⟨w,u,hc,hD,hn⟩

noncomputable def output [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (w : Pattern L I J N p)
    (v : L × (J ⊕ I)) : Localization.Away (den A B w) :=
  algebraMap (MvPolynomial (Param P w) ℂ) (Localization.Away (den A B w))
      (num A B w v)*IsLocalization.Away.invSelf (den A B w)

theorem output_recovers [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (w : Pattern L I J N p)
    (u : Param P w → ℂ) (hD : eval u (den A B w) ≠ 0)
    (y : L → J → ℂ) (z : L → I → ℂ)
    (hn : ∀ v,eval u (num A B w v)=eval u (den A B w)*actual y z v) :
    (fun v => RationalIncidence.specialize (den A B w) u hD (output A B w v))=
      actual y z := by
  funext v
  have h := congrArg (RationalIncidence.specialize (den A B w) u hD)
    (IsLocalization.Away.mul_invSelf (S:=Localization.Away (den A B w)) (den A B w))
  rw [map_mul,ScalarRadialIncidence.specialize_poly,map_one] at h
  simp only [output,map_mul,ScalarRadialIncidence.specialize_poly,hn]
  calc
    _ = actual y z v*(eval u (den A B w)*
        RationalIncidence.specialize (den A B w) u hD
          (IsLocalization.Away.invSelf (den A B w))) := by ring
    _ = _ := by rw [h,mul_one]

set_option maxHeartbeats 2000000 in
/-- One nonzero polynomial excludes all actual coupled-group
incidences under the exact strict parameter deficit. -/
theorem exclusion [Fintype P] [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (N p : ℕ)
    (hg : 2 ≤ Fintype.card L) (hN : 2*Fintype.card L-1 ≤ N)
    (hp : Fintype.card L+1 ≤ p)
    (hbudget : Fintype.card P < Fintype.card L*(Fintype.card L+1)) :
    ∃ Q : MvPolynomial (L × (J ⊕ I)) ℂ,Q ≠ 0 ∧
      ∀ (x : P → ℂ) (y : L → J → ℂ) (z : L → I → ℂ),
        N ≤ Matrix.rank (fun i j => eval x (A i j)) →
        (∀ mu : ℂ,p ≤ Matrix.rank (fun i j => eval x (B i j)-mu*eval x (A i j))) →
        Incident (fun i j => eval x (A i j)) (fun i j => eval x (B i j)) y z →
        eval (actual y z) Q=0 := by
  classical
  let K := {w : Pattern L I J N p // den A B w ≠ 0 ∧
    Nat.card (Param P w) < Fintype.card (L × (J ⊕ I))}
  let : Fintype K := Fintype.ofFinite _
  let I₀ (w : K) := Param P w.val
  let : ∀ w : K,Fintype (I₀ w) := fun w => paramFintype w.val
  obtain ⟨Q,hQ,hzero⟩ := RationalIncidence.finite_chart_relation I₀
    (fun w => den A B w.val) (fun w => w.property.1)
    (fun w => output A B w.val) (fun w => by
      rw [← Nat.card_eq_fintype_card]
      exact w.property.2)
  refine ⟨Q,hQ,?_⟩
  intro x y z ha hb hi
  obtain ⟨w,u,hc,hD,hn⟩ := covers A B x y z hg hN hp ha hb hi
  have hd : den A B w ≠ 0 := by
    intro hz
    apply hD
    rw [hz,map_zero]
  have hlt : Nat.card (Param P w) < Fintype.card (L × (J ⊕ I)) := by
    rw [Fintype.card_prod,Fintype.card_sum]
    omega
  let k : K := ⟨w,hd,hlt⟩
  have H := hzero k u hD
  change eval (fun v => RationalIncidence.specialize (den A B w) u hD
      (output A B w v)) Q=0 at H
  rwa [output_recovers A B w u hD y z hn] at H

#print axioms param_card
#print axioms covers_shared
#print axioms covers
#print axioms exclusion

end ResearchVerification.Friedland.SquareH2.GroupChartCover
