import ResearchVerification.Friedland.TripleOwnConormal
import ResearchVerification.Friedland.AmbientMinrank

/-! Polynomialize the actual variable-direction secant recovery.
A direction chart and the exact set of ordered lost cells are inputs.
Multiply the recovered tensor by the product of nonzero secant
evaluations, rather than introducing free inverse variables.
The finite direction charts and their cardinality bounds, and
multi-equation incidence, remain separate proof obligations. -/

namespace ResearchVerification.Friedland.TripleSecantPolynomialChart

open TripleOwnConormal MvPolynomial
open scoped BigOperators

variable {I P : Type}

abbrev Cell (I : Type) := I × I

abbrev Param (P : Type) {h : ℕ} (e : Fin h ↪ I)
    (q : Fin h × I) (L : Finset (Cell I)) :=
  P ⊕ (RowRankCharts.Param e q ⊕ {p : Cell I // p ∈ L})

def active [Fintype I] [DecidableEq I] (L : Finset (Cell I)) :
    Finset (Cell I) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ p ∉ L)

noncomputable def secantPoly {h : ℕ} (s t : I → ℂ)
    (e : Fin h ↪ I) (q : Fin h × I) (L : Finset (Cell I))
    (chi : Fin 3 → MvPolynomial P ℂ) (p : Cell I) :
    MvPolynomial (Param P e q L) ℂ :=
  ∑ l,rename Sum.inl (chi l)*C (line s t p.1 p.2 l)

noncomputable def denominator [Fintype I] [DecidableEq I] {h : ℕ}
    (s t : I → ℂ) (e : Fin h ↪ I) (q : Fin h × I)
    (L : Finset (Cell I)) (chi : Fin 3 → MvPolynomial P ℂ) :
    MvPolynomial (Param P e q L) ℂ :=
  ∏ p ∈ active L,secantPoly s t e q L chi p

noncomputable def otherDen [Fintype I] [DecidableEq I] {h : ℕ}
    (s t : I → ℂ) (e : Fin h ↪ I) (q : Fin h × I)
    (L : Finset (Cell I)) (chi : Fin 3 → MvPolynomial P ℂ) (p : Cell I) :
    MvPolynomial (Param P e q L) ℂ :=
  ∏ a ∈ (active L).erase p,secantPoly s t e q L chi a

noncomputable def lastChart [Fintype I] [DecidableEq I] {h : ℕ}
    (s t : I → ℂ) (e : Fin h ↪ I) (q : Fin h × I)
    (L : Finset (Cell I)) (chi : Fin 3 → MvPolynomial P ℂ) (i j : I) :
    MvPolynomial (Param P e q L) ℂ :=
  if i=j then 0
  else if hl : (i,j) ∈ L then
    denominator s t e q L chi * X (.inr (.inr ⟨(i,j),hl⟩))
  else
    C (s j-s i) * otherDen s t e q L chi (i,j) *
      rename (fun v => Sum.inr (Sum.inl v)) (RowRankCharts.chart e q i j)

noncomputable def tensorChart [Fintype I] [DecidableEq I] {h : ℕ}
    (s t : I → ℂ) (e : Fin h ↪ I) (q : Fin h × I)
    (L : Finset (Cell I)) (chi : Fin 3 → MvPolynomial P ℂ)
    (l : Fin 3) (i j : I) : MvPolynomial (Param P e q L) ℂ :=
  if i=j then 0 else
    C (line s t i j l/(s j-s i))*lastChart s t e q L chi i j

noncomputable def pack {h : ℕ} {e : Fin h ↪ I} {q : Fin h × I} {L : Finset (Cell I)}
    (u : P → ℂ) (w : RowRankCharts.Param e q → ℂ)
    (F : Tensor I) (c : ℂ) : Param P e q L → ℂ
  | .inl p => u p
  | .inr (.inl p) => w p
  | .inr (.inr p) => F (2,p.val.1,p.val.2)/c

/-- Exact simultaneous recovery of all tensor entries, after one
nonzero common scaling. Every inactive secant is represented by
its genuine free coordinate; no denominator is inverted at zero. -/
theorem chart_recovers [Fintype I] [DecidableEq I] {h : ℕ}
    (s t : I → ℂ) (hs : Function.Injective s)
    (F : Tensor I) (hF : Conditions s t F) (x : Fin 3 → ℂ)
    (L : Finset (Cell I))
    (hL : ∀ i j, i ≠ j → ((i,j) ∈ L ↔ secantEval s t x i j=0))
    (e : Fin h ↪ I) (q : Fin h × I)
    (chi : Fin 3 → MvPolynomial P ℂ) (u : P → ℂ)
    (hu : ∀ l,eval u (chi l)=x l)
    (c : ℂ) (w : RowRankCharts.Param e q → ℂ)
    (hw : ∀ i j,eval w (RowRankCharts.chart e q i j)=contraction F x i j/c) :
    let v : Param P e q L → ℂ := pack u w F c
    eval v (denominator s t e q L chi) ≠ 0 ∧
      ∀ l i j,eval v (tensorChart s t e q L chi l i j)=
        F (l,i,j)/c*eval v (denominator s t e q L chi) := by
  let v : Param P e q L → ℂ := pack u w F c
  let D := denominator s t e q L chi
  change eval v D ≠ 0 ∧ ∀ l i j,eval v (tensorChart s t e q L chi l i j)=
    F (l,i,j)/c*eval v D
  have hdir : v ∘ Sum.inl=u := rfl
  have hmat : v ∘ (fun z => Sum.inr (Sum.inl z))=w := rfl
  have hsec (p : Cell I) :
      eval v (secantPoly s t e q L chi p)=secantEval s t x p.1 p.2 := by
    simp only [secantPoly,map_sum,map_mul,eval_C,eval_rename,hdir,hu,secantEval]
  have hD : eval v D ≠ 0 := by
    change eval v (denominator s t e q L chi) ≠ 0
    rw [denominator,map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have H := (Finset.mem_filter.mp hp).2
    rw [hsec]
    exact fun hz => H.2 ((hL p.1 p.2 H.1).mpr hz)
  refine ⟨hD,?_⟩
  have hlast (i j : I) :
      eval v (lastChart s t e q L chi i j)=F (2,i,j)/c*eval v D := by
    by_cases hij : i=j
    · subst j
      simp [lastChart,hF.1]
    · by_cases hl : (i,j) ∈ L
      · simp only [lastChart,if_neg hij,dif_pos hl,map_mul,eval_X]
        change eval v D*(F (2,i,j)/c)=_
        ring
      · have ha : (i,j) ∈ active L := by simp [active,hij,hl]
        have hprod : otherDen s t e q L chi (i,j) *
            secantPoly s t e q L chi (i,j)=D := by
          change (∏ p ∈ (active L).erase (i,j),secantPoly s t e q L chi p)*
            secantPoly s t e q L chi (i,j)=
            ∏ p ∈ active L,secantPoly s t e q L chi p
          exact Finset.prod_erase_mul _ _ ha
        have hp := congrArg (eval v) hprod
        rw [map_mul,hsec] at hp
        calc
          _ = (s j-s i)*eval v (otherDen s t e q L chi (i,j))*
              (contraction F x i j/c) := by
            simp only [lastChart,if_neg hij,dif_neg hl,map_mul,eval_C,
              eval_rename,hmat,hw]
          _ = (eval v (otherDen s t e q L chi (i,j))/c)*
              ((s j-s i)*contraction F x i j) := by ring
          _ = F (2,i,j)/c*(eval v (otherDen s t e q L chi (i,j))*
              secantEval s t x i j) := by rw [scaled_contraction s t F hF x i j]; ring
          _ = _ := by rw [hp]
  intro l i j
  by_cases hij : i=j
  · subst j
    simp [tensorChart,hF.1]
  · have hn : s j-s i ≠ 0 := sub_ne_zero.mpr (fun H => hij (hs H).symm)
    have hf : F (l,i,j)=F (2,i,j)*line s t i j l/(s j-s i) := by
      apply (eq_div_iff hn).mpr
      rw [mul_comm (F (l,i,j)) (s j-s i)]
      exact scaled_cell s t F hF i j l
    simp only [tensorChart,if_neg hij,map_mul,eval_C,hlast]
    rw [hf]
    ring

/-- Cover the full nonzero-contraction stratum by the actual
rank-size row charts. The extra multiplier is nonzero. -/
theorem covers_nonzero [Fintype I] [DecidableEq I]
    (s t : I → ℂ) (hs : Function.Injective s)
    (F : Tensor I) (hF : Conditions s t F) (x : Fin 3 → ℂ)
    (hx : contraction F x ≠ 0) (L : Finset (Cell I))
    (hL : ∀ i j, i ≠ j → ((i,j) ∈ L ↔ secantEval s t x i j=0))
    (chi : Fin 3 → MvPolynomial P ℂ) (u : P → ℂ)
    (hu : ∀ l,eval u (chi l)=x l) :
    ∃ (e : Fin (contraction F x).rank ↪ I)
      (q : Fin (contraction F x).rank × I) (c : ℂ),
      c ≠ 0 ∧ ∃ v : Param P e q L → ℂ,
        ∀ l i j,eval v (tensorChart s t e q L chi l i j)=c*F (l,i,j) := by
  obtain ⟨e,q,c,hc,w,hw⟩ := RowRankCharts.covers_nonzero (contraction F x) hx
  let v : Param P e q L → ℂ := pack u w F c
  obtain ⟨hd,H⟩ := chart_recovers s t hs F hF x L hL e q chi u hu c w hw
  refine ⟨e,q,eval v (denominator s t e q L chi)/c,div_ne_zero hd hc,v,?_⟩
  intro l i j
  rw [H l i j]
  ring

open scoped Classical in
theorem card_param [Fintype P] [Fintype I] {h : ℕ}
    (e : Fin h ↪ I) (q : Fin h × I) (L : Finset (Cell I)) :
    Fintype.card (Param P e q L)=Fintype.card P+
      ((Fintype.card I-h)*h+(h*Fintype.card I-1))+L.card := by
  rw [Fintype.card_sum,Fintype.card_sum,RowRankCharts.card_param,Fintype.card_coe]
  omega

open scoped Classical in
/-- Given the direction-stratum bound, this is the first term of
the exact projective triple low-rank incidence count. The bound
on direction and lost coordinates is an explicit input here. -/
theorem unmarked_budget [Fintype P] [Fintype I] {h : ℕ}
    (e : Fin h ↪ I) (q : Fin h × I) (L : Finset (Cell I))
    (H : ℕ) (hh : h ≤ H) (hm : H ≤ Fintype.card I)
    (hdir : Fintype.card P+L.card ≤ 4) :
    Fintype.card (Param P e q L) <
      H*(Fintype.card I+Fintype.card I-H)+4 := by
  have hp : 0<h := Nat.zero_lt_of_lt q.1.isLt
  have hn : 0<Fintype.card I := hp.trans_le (hh.trans hm)
  have hb := AmbientMinrank.chart_budget (Fintype.card I)
    (Fintype.card I) h H hh hm hm hp hn
  rw [card_param]
  omega

#print axioms chart_recovers
#print axioms covers_nonzero
#print axioms card_param
#print axioms unmarked_budget

end ResearchVerification.Friedland.TripleSecantPolynomialChart
