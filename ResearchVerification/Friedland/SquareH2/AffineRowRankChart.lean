import ResearchVerification.Friedland.RowRankCharts
import ResearchVerification.Friedland.MultiRadialFiniteCover

/-! The affine (including zero rank) form of the already checked
projective row rank charts. A selected basis has identity rows, and
only its genuinely free entries and unselected row coefficients are
parameters. Later projectivization normalizes one nonzero entry of
a homogeneous coefficient family, not an arbitrary inverse entry. -/

namespace ResearchVerification.Friedland.SquareH2.AffineRowRankChart

open MvPolynomial
open scoped BigOperators

variable {I J : Type} {h : ℕ}

abbrev Param (e : Fin h ↪ I) :=
  (KernelPivotChart.Outside e × Fin h) ⊕ (Fin h × J)

noncomputable def first (e : Fin h ↪ I) (i : I) (l : Fin h) :
    MvPolynomial (Param (J:=J) e) ℂ := by
  classical
  exact if hi : i ∈ Set.range e then
    C (if Classical.choose hi=l then 1 else 0)
  else X (.inl (⟨i,hi⟩,l))

noncomputable def second (e : Fin h ↪ I) (l : Fin h) (j : J) :
    MvPolynomial (Param e) ℂ :=
  X (.inr (l,j))

noncomputable def chart (e : Fin h ↪ I) (i : I) (j : J) :
    MvPolynomial (Param e) ℂ :=
  ∑ l,first e i l*second e l j

def pack (e : Fin h ↪ I) (A : I → Fin h → ℂ) (B : Fin h → J → ℂ) :
    Param e → ℂ :=
  Sum.elim (fun q => A q.1.val q.2) (fun q => B q.1 q.2)

theorem first_eval (e : Fin h ↪ I) (A : I → Fin h → ℂ) (B : Fin h → J → ℂ)
    (hA : ∀ l k,A (e l) k=if l=k then 1 else 0) (i : I) (l : Fin h) :
    eval (pack e A B) (first e i l)=A i l := by
  classical
  by_cases hi : i ∈ Set.range e
  · have H := hA (Classical.choose hi) l
    rw [Classical.choose_spec hi] at H
    simp [first,hi,H]
  · simp [first,hi,pack]

theorem chart_eval (e : Fin h ↪ I) (A : I → Fin h → ℂ) (B : Fin h → J → ℂ)
    (hA : ∀ l k,A (e l) k=if l=k then 1 else 0) (i : I) (j : J) :
    eval (pack e A B) (chart e i j)=∑ l,A i l*B l j := by
  simp only [chart,map_sum,map_mul,first_eval e A B hA,second,eval_X]
  rfl

/-- Every actual rank stratum, including the zero matrix, is covered. -/
theorem covers [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    ∃ (e : Fin M.rank ↪ I) (u : Param (J:=J) e → ℂ),
      ∀ i j,eval u (chart e i j)=M i j := by
  classical
  obtain ⟨e,A,B,hfac,hA,_⟩ := RowRankCharts.row_factor M
  refine ⟨e,pack e A B,?_⟩
  intro i j
  rw [chart_eval e A B hA,hfac]

open scoped Classical in
theorem card_param [Fintype I] [Fintype J] (e : Fin h ↪ I) :
    Nat.card (Param (J:=J) e)=h*(Fintype.card I+Fintype.card J-h) := by
  have hI : h ≤ Fintype.card I := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  have H : Nat.card (Param (J:=J) e)=
      (Fintype.card I-h)*h+h*Fintype.card J := by
    rw [Nat.card_sum,Nat.card_prod,Nat.card_prod,Nat.card_fin,
      Nat.card_fin,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      MultiRadialFiniteCover.outside_card]
  rw [H]
  obtain ⟨d,hd⟩ : ∃ d,Fintype.card I=h+d := ⟨Fintype.card I-h,by omega⟩
  rw [hd,show h+d-h=d by omega,
    show h+d+Fintype.card J-h=d+Fintype.card J by omega]
  ring

/-- Genuine rank-size strips have a left/right inverse. No
additional independent coefficient is introduced by this theorem. -/
theorem left_inverse [Fintype I] [Fintype J] (M : Matrix I J ℂ)
    (h : M.rank=Fintype.card J) :
    ∃ L : Matrix J I ℂ,L*M=1 := by
  classical
  have hT : M.transpose.rank=Fintype.card J := by rw [Matrix.rank_transpose,h]
  change Module.finrank ℂ (LinearMap.range M.transpose.mulVecLin)=Fintype.card J at hT
  have hs : Function.Surjective M.transpose.mulVec := by
    change Function.Surjective M.transpose.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [hT,Module.finrank_pi]
  obtain ⟨N,hN⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  refine ⟨N.transpose,?_⟩
  have H := congrArg Matrix.transpose hN
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] using H

theorem right_inverse [Fintype I] [Fintype J] (M : Matrix I J ℂ)
    (h : M.rank=Fintype.card I) :
    ∃ R : Matrix J I ℂ,M*R=1 := by
  classical
  have hs : Function.Surjective M.mulVec := by
    change Function.Surjective M.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    change M.rank=Module.finrank ℂ (I → ℂ)
    rw [h,Module.finrank_pi]
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs

#print axioms covers
#print axioms card_param
#print axioms left_inverse
#print axioms right_inverse

end ResearchVerification.Friedland.SquareH2.AffineRowRankChart
