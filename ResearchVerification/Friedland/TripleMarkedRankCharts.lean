import ResearchVerification.Friedland.TripleOwnConormal
import ResearchVerification.Friedland.AmbientMinrank

/-! Marked contraction charts for the square H2 three-plane proof
(odd-axis-complete-rank-strata/PROOF.md, section 5).
At a marked direction k, the complementary matrix has size (m-1)^2;
its nonzero rank-h projective chart plus the actual lost row/column
coordinates parametrizes the original tensor, up to one nonzero scale.
No assumption about independence of the original tangent equations.
The rank-zero and unmarked-direction strata, multi-equation radial
incidence, and final H2 are not asserted by this module. -/

namespace ResearchVerification.Friedland.TripleMarkedRankCharts

open TripleOwnConormal MvPolynomial

variable {I : Type}

def markedMatrix (s t : I → ℂ) (F : Tensor I) (k : I) :
    Matrix (Other k) (Other k) ℂ :=
  fun i j => contraction F (head s t k) i.val j.val

abbrev Param {k : I} {h : ℕ} (e : Fin h ↪ Other k)
    (q : Fin h × Other k) :=
  RowRankCharts.Param e q ⊕ (Other k ⊕ Other k)

noncomputable def lastChart {k : I} {h : ℕ} (s t : I → ℂ)
    (e : Fin h ↪ Other k) (q : Fin h × Other k) (i j : I) :
    MvPolynomial (Param e q) ℂ := by
  classical
  exact if hij : i=j then 0
  else if hi : i=k then
    X (.inr (.inl ⟨j,fun hj => hij (hi.trans hj.symm)⟩))
  else if hj : j=k then
    X (.inr (.inr ⟨i,hi⟩))
  else
    C ((s j-s i)/secantEval s t (head s t k) i j) *
      rename Sum.inl (RowRankCharts.chart e q ⟨i,hi⟩ ⟨j,hj⟩)

noncomputable def tensorChart {k : I} {h : ℕ} (s t : I → ℂ)
    (e : Fin h ↪ Other k) (q : Fin h × Other k)
    (l : Fin 3) (i j : I) : MvPolynomial (Param e q) ℂ := by
  classical
  exact if i=j then 0 else
    C (line s t i j l/(s j-s i))*lastChart s t e q i j

noncomputable def pack {k : I} {h : ℕ} {e : Fin h ↪ Other k} {q : Fin h × Other k}
    (F : Tensor I) (scale : ℂ) (x : RowRankCharts.Param e q → ℂ) :
    Param e q → ℂ
  | .inl a => x a
  | .inr (.inl j) => F (2,k,j.val)/scale
  | .inr (.inr i) => F (2,i.val,k)/scale

/-- A normalized low-rank chart of the actual complementary matrix
recovers every tensor coordinate, with exactly the genuine lost
coordinates as extra variables. -/
theorem chart_recovers {k : I} {h : ℕ} (s t : I → ℂ)
    (hs : Function.Injective s)
    (hg : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      secantEval s t (head s t k) i j ≠ 0)
    (F : Tensor I) (hF : Conditions s t F)
    (e : Fin h ↪ Other k) (q : Fin h × Other k)
    (scale : ℂ) (x : RowRankCharts.Param e q → ℂ)
    (hQ : ∀ i j,eval x (RowRankCharts.chart e q i j)=
      markedMatrix s t F k i j/scale) :
    ∀ l i j,eval (pack F scale x) (tensorChart s t e q l i j)=
      F (l,i,j)/scale := by
  classical
  have hrename (P : MvPolynomial (RowRankCharts.Param e q) ℂ) :
      eval (pack F scale x) (rename Sum.inl P)=eval x P := by
    rw [eval_rename]
    rfl
  have hlast (i j : I) :
      eval (pack F scale x) (lastChart s t e q i j)=F (2,i,j)/scale := by
    by_cases hij : i=j
    · subst j
      simp [lastChart,hF.1]
    · by_cases hi : i=k
      · subst i
        simp [lastChart,hij,pack]
      · by_cases hj : j=k
        · subst j
          simp [lastChart,hij,pack]
        · have hn := hg i j k hij hi hj
          have hr := recover_last s t F hF (head s t k) i j hn
          calc
            _ = ((s j-s i)/secantEval s t (head s t k) i j)*
                (contraction F (head s t k) i j/scale) := by
              simp [lastChart,hij,hi,hj,hrename,hQ,markedMatrix]
            _ = _ := by rw [hr]; ring
  intro l i j
  by_cases hij : i=j
  · subst j
    simp [tensorChart,hF.1]
  · have hd : s j-s i ≠ 0 :=
      sub_ne_zero.mpr (fun H => hij (hs H).symm)
    have hf : F (l,i,j)=F (2,i,j)*line s t i j l/(s j-s i) := by
      apply (eq_div_iff hd).mpr
      rw [mul_comm (F (l,i,j)) (s j-s i)]
      exact scaled_cell s t F hF i j l
    simp only [tensorChart,if_neg hij,map_mul,eval_C,hlast]
    rw [hf]
    ring

open scoped Classical in
/-- The finite family of marked charts covers every tensor with
a nonzero complementary contraction, in the exact original
normal form. The scale is a nonzero selected matrix entry. -/
theorem covers_nonzero [Fintype I] (s t : I → ℂ)
    (hs : Function.Injective s)
    (hg : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      secantEval s t (head s t k) i j ≠ 0)
    (F : Tensor I) (hF : Conditions s t F) (k : I)
    (hQ : markedMatrix s t F k ≠ 0) :
    ∃ (e : Fin (markedMatrix s t F k).rank ↪ Other k)
      (q : Fin (markedMatrix s t F k).rank × Other k) (scale : ℂ),
      scale ≠ 0 ∧ ∃ x : Param e q → ℂ,
        ∀ l i j,eval x (tensorChart s t e q l i j)=F (l,i,j)/scale := by
  classical
  obtain ⟨e,q,c,hc,x,hx⟩ :=
    RowRankCharts.covers_nonzero (markedMatrix s t F k) hQ
  exact ⟨e,q,c,hc,pack F c x,chart_recovers s t hs hg F hF e q c x hx⟩

open scoped Classical in
/-- Package the rank index as a natural number rather than exposing
the Fintype instance used to compute the complementary matrix rank.
The span dimension is independent of that instance. -/
theorem covers_rank_bound [Fintype I] (s t : I → ℂ)
    (hs : Function.Injective s)
    (hg : ∀ i j k : I,i ≠ j → i ≠ k → j ≠ k →
      secantEval s t (head s t k) i j ≠ 0)
    (F : Tensor I) (hF : Conditions s t F) (k : I)
    (hQ : markedMatrix s t F k ≠ 0) (H : ℕ)
    (hR : Module.finrank ℂ (Submodule.span ℂ
      (Set.range (markedMatrix s t F k).col)) ≤ H) :
    ∃ (h : ℕ) (e : Fin h ↪ Other k) (q : Fin h × Other k) (c : ℂ),
      h ≤ H ∧ c ≠ 0 ∧ ∃ x : Param e q → ℂ,
        ∀ l i j,eval x (tensorChart s t e q l i j)=F (l,i,j)/c := by
  obtain ⟨e,q,c,hc,u,hu⟩ := covers_nonzero s t hs hg F hF k hQ
  refine ⟨_,e,q,c,?_,hc,u,hu⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  exact hR

open scoped Classical in
/-- Exact projective count h(2(m-1)-h)-1+2(m-1), written
in non-truncated summands. -/
theorem card_param [Fintype I] {k : I} {h : ℕ}
    (e : Fin h ↪ Other k) (q : Fin h × Other k) :
    Fintype.card (Param e q)=
      (Fintype.card I-1-h)*h+(h*(Fintype.card I-1)-1)+2*(Fintype.card I-1) := by
  have ho : Fintype.card (Other k)=Fintype.card I-1 := by
    rw [Fintype.card_subtype_compl (fun i : I => i=k),Fintype.card_subtype_eq]
  have hrow := RowRankCharts.card_param e q
  have hsum : Fintype.card (Other k ⊕ Other k) =
      Fintype.card (Other k)+Fintype.card (Other k) := by
    rw [Fintype.card_sum]
  rw [Fintype.card_sum]
  simp only [← Nat.card_eq_fintype_card] at hrow hsum ho ⊢
  rw [ho] at hrow hsum
  omega

open scoped Classical in
theorem card_lt_bound [Fintype I] {k : I} {h : ℕ}
    (e : Fin h ↪ Other k) (q : Fin h × Other k) (H : ℕ)
    (hh : h ≤ H) (hH : H ≤ Fintype.card I-1) :
    Fintype.card (Param e q) <
      H*((Fintype.card I-1)+(Fintype.card I-1)-H)+2*(Fintype.card I-1) := by
  have hp : 0<h := Nat.zero_lt_of_lt q.1.isLt
  have hn : 0<Fintype.card I-1 := hp.trans_le (hh.trans hH)
  have hb := AmbientMinrank.chart_budget (Fintype.card I-1)
    (Fintype.card I-1) h H hh hH hH hp hn
  rw [card_param]
  omega

#print axioms chart_recovers
#print axioms covers_nonzero
#print axioms covers_rank_bound
#print axioms card_param
#print axioms card_lt_bound

end ResearchVerification.Friedland.TripleMarkedRankCharts
