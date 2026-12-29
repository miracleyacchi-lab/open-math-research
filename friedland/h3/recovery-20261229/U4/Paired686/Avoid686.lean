import Charts685

namespace RectangularH3.PaperPencil.Pair724
open MvPolynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 100000
variable {a b r : ℕ}

abbrev Axes (a b : ℕ) := Fin a ⊕ Fin b
abbrev Choice (a b r : ℕ) := Fin b × (Fin r → Axes a b)
abbrev Vars (d : Choice a b r) :=
  (Axes a b ⊕ Axes a b) ⊕ (Σ k : Fin r, paperPointFreeP60 (d.2 k))

theorem freeCard (s : Axes a b) : Fintype.card (paperPointFreeP60 s)=a+b-1 := by
  cases s with
  | inl i =>
    change Fintype.card ({k:Fin a // k≠i}⊕Fin b)=_
    rw [Fintype.card_sum,Fintype.card_subtype_compl (fun k:Fin a=>k=i),Fintype.card_subtype_eq,
      Fintype.card_fin,Fintype.card_fin]
    have := i.isLt;omega
  | inr j =>
    change Fintype.card (Fin a⊕{k:Fin b // k≠j})=_
    rw [Fintype.card_sum,Fintype.card_subtype_compl (fun k:Fin b=>k=j),Fintype.card_subtype_eq,
      Fintype.card_fin,Fintype.card_fin]
    have := j.isLt;omega

local instance coords (a b r : ℕ) : Fintype (PaperPairOnly2135 a b r) := by
  unfold PaperPairOnly2135
  infer_instance

theorem budget (d : Choice a b r) (hr : 2*(a+b)<r) :
    Fintype.card (Vars d)<Fintype.card (PaperPairOnly2135 a b r) := by
  have hb : 0<b := Nat.zero_lt_of_lt d.1.isLt
  change _<Fintype.card (Fin r × Fin a ⊕ Fin r × Fin b)
  simp only [Vars,Axes,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,
    freeCard,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  have eq : r*(a+b-1)+r=r*a+r*b := by
    calc
      r*(a+b-1)+r=r*(a+b-1+1):=by ring
      _=r*a+r*b:=by rw [show a+b-1+1=a+b by omega,Nat.mul_add]
  omega

def coeff (d : Choice a b r) (i : Fin a) (j : Fin b) : MvPolynomial (Vars d) ℂ :=
  X (.inl (.inl (.inl i))) * X (.inl (.inl (.inr j))) -
  X (.inl (.inr (.inl i))) * X (.inl (.inr (.inr j)))

def chart (d : Choice a b r) (k : Fin r) :=
  paperPivotPairP60 (coeff d) d.1 (d.2 k) (fun v=>X (.inr ⟨k,v⟩))

def full (d : Choice a b r) : PaperPairOnly2135 a b r → MvPolynomial (Vars d) ℂ :=
  Sum.elim (fun t : Fin r × Fin a =>chart d t.1 (.inl t.2))
           (fun t : Fin r × Fin b =>chart d t.1 (.inr t.2))

/-- V24 Lemma 7.24. A single nonvanishing test forbids every
    nonzero difference of two product forms on all r original pairs.
    Redundant parameters are affordable for r>2(a+b). -/
theorem avoid (hr : 2*(a+b)<r) :
    ∃ q : MvPolynomial (PaperPairOnly2135 a b r) ℂ, q≠0 ∧
      ∀ z, eval z q≠0 → ∀ (A C : Fin a→ℂ) (B D : Fin b→ℂ),
       (∀ k : Fin r, (∑ j, (∑ i, (A i*B j-C i*D j)*z (.inl (k,i)))*z (.inr (k,j)))=0) →
       ∀ i j, A i*B j=C i*D j := by
  classical
  obtain ⟨q,nq,van⟩:=SharedSpine.finite_polynomial_images_proper_monomial_count
    (S:=fun d : Choice a b r=>Vars d) (fun d=>budget d hr) full
  refine ⟨q,nq,?_⟩
  intro z nz A C B D zero i j
  by_contra ne
  let H (i : Fin a) (j : Fin b) := A i*B j-C i*D j
  have hn : H i j≠0 := sub_ne_zero.mpr ne
  let x (k : Fin r) (i : Fin a) := z (.inl (k,i))
  let y (k : Fin r) (j : Fin b) := z (.inr (k,j))
  choose s v read using fun k => paper_actual_zero_pair_chart_p60 H i j hn (x k) (y k) (zero k)
  let d : Choice a b r := (j,s)
  let u : Vars d → ℂ := Sum.elim (Sum.elim (Sum.elim A B) (Sum.elim C D)) (fun t=>v t.1 t.2)
  have ev (m : Fin a) (n : Fin b) : eval u (coeff d m n)=H m n := by
    rw [coeff,map_sub,map_mul,map_mul,eval_X,eval_X,eval_X,eval_X];rfl
  have coord (k : Fin r) (l : Axes a b) : eval u (chart d k l)=Sum.elim (x k) (y k) l := by
    unfold chart
    rw [paper_pivot_pair_natural_p60]
    simp only [ev,eval_X]
    exact congrFun (read k) l
  have all : (fun t=>eval u (full d t))=z := by
    funext t
    rcases t with ⟨k,m⟩|⟨k,n⟩
    · exact coord k (.inl m)
    · exact coord k (.inr n)
  have bad:=van d u
  rw [all] at bad
  exact nz bad
#print axioms avoid
end
end RectangularH3.PaperPencil.Pair724
