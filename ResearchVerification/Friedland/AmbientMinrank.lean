import ResearchVerification.Friedland.ScalarRadialIncidence
import ResearchVerification.Friedland.RowRankCharts

/-! The ambient scalar minrank gate r >= h(m+n-h), with the actual
shared rank-one radial evaluations and every nonzero low-rank matrix
quantified after the factors. Derived from projective rank charts. -/

namespace ResearchVerification.Friedland.AmbientMinrank

open MvPolynomial
open scoped BigOperators

theorem chart_budget (m n h H : ℕ)
    (hh : h ≤ H) (hHm : H ≤ m) (hHn : H ≤ n)
    (hp : 0 < h) (hn : 0 < n) :
    (m-h)*h+(h*n-1)<H*(m+n-H) := by
  obtain ⟨d,rfl⟩ : ∃ d,H=h+d := ⟨H-h,by omega⟩
  obtain ⟨a,rfl⟩ : ∃ a,m=h+d+a := ⟨m-(h+d),by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b,n=h+d+b := ⟨n-(h+d),by omega⟩
  have hm : h+d+a-h=d+a := by omega
  have hsum : h+d+a+(h+d+b)-(h+d)=h+d+a+b := by omega
  rw [hm,hsum]
  have hpos : 0<h*(h+d+b) := Nat.mul_pos hp hn
  have H : (d+a)*h+h*(h+d+b) ≤ (h+d)*(h+d+a+b) := by
    calc
      _ ≤ (d+a)*h+h*(h+d+b)+d*(d+a+b) := Nat.le_add_right _ _
      _ = _ := by ring
  omega

section

variable {J C R : Type} [Fintype J] [Fintype C] [Fintype R]

abbrev Pattern (J C : Type) (H : ℕ) :=
  Σ h : Fin (H+1), (Fin h.val ↪ J) × (Fin h.val × C)

abbrev Param {H : ℕ} (p : Pattern J C H) :=
  RowRankCharts.Param p.2.1 p.2.2

/-- One tuple excludes all nonzero matrices with rank at most H.
The polynomial excludes bad tuples before the tested matrix is chosen. -/
theorem radial_minrank_open (H : ℕ) (hH : 0 < H)
    (hm : H ≤ Fintype.card J) (hn : H ≤ Fintype.card C)
    (hR : H*(Fintype.card J+Fintype.card C-H) ≤ Fintype.card R) :
    ∃ Q : MvPolynomial (R × (J ⊕ C)) ℂ,Q ≠ 0 ∧
      ∀ v : R × (J ⊕ C) → ℂ, eval v Q ≠ 0 →
        ∀ M : Matrix J C ℂ, M.rank ≤ H →
          (∀ r,(∑ i,∑ j,M i j*v (r,.inl i)*v (r,.inr j))=0) → M=0 := by
  classical
  let K := Pattern J C H
  let : Fintype K := Fintype.ofFinite _
  let : ∀ k : K,Fintype (Param k) := fun _ => inferInstance
  have hJ : Nonempty J := Fintype.card_pos_iff.mp (hH.trans_le hm)
  have hC : 0<Fintype.card C := hH.trans_le hn
  have hbudget (k : K) : Fintype.card (Param k)<Fintype.card R := by
    have hk : k.1.val ≤ H := by have h := k.1.isLt; omega
    have hpos : 0<k.1.val := Nat.zero_lt_of_lt k.2.2.1.isLt
    change Fintype.card (RowRankCharts.Param k.2.1 k.2.2)<Fintype.card R
    rw [RowRankCharts.card_param]
    exact (chart_budget _ _ _ _ hk hm hn hpos hC).trans_le hR
  choose Q hQ hzero using fun k : K =>
    ScalarRadialIncidence.radial_relation
      (R:=R) (RowRankCharts.chart k.2.1 k.2.2) hJ (hbudget k)
  have hprod : (∏ k,Q k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ k
  refine ⟨∏ k,Q k,hprod,?_⟩
  intro v hv M hMr hrad
  have hvprod : (∏ k,eval v (Q k)) ≠ 0 := by simpa only [map_prod] using hv
  by_contra hM
  obtain ⟨e,q,scale,hscale,x,hx⟩ := RowRankCharts.covers_nonzero M hM
  let k : K := ⟨⟨M.rank,by omega⟩,e,q⟩
  have hx' (i : J) (j : C) :
      eval x (RowRankCharts.chart k.2.1 k.2.2 i j)=M i j/scale := hx i j
  have hentry : ∃ i j,M i j ≠ 0 := by
    by_contra! he
    apply hM
    ext i j
    exact he i j
  obtain ⟨i,j,hij⟩ := hentry
  have hnonzero : ∃ i j,eval x (RowRankCharts.chart k.2.1 k.2.2 i j) ≠ 0 :=
    ⟨i,j,by rw [hx']; exact div_ne_zero hij hscale⟩
  have hbad (r : R) :
      (∑ i,∑ j,eval x (RowRankCharts.chart k.2.1 k.2.2 i j)*v (r,.inl i)*v (r,.inr j))=0 := by
    simp_rw [hx']
    have he : (∑ i,∑ j,M i j/scale*v (r,.inl i)*v (r,.inr j))=
        (∑ i,∑ j,M i j*v (r,.inl i)*v (r,.inr j))/scale := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he,hrad,zero_div]
  exact (Finset.prod_ne_zero_iff.mp hvprod k (Finset.mem_univ k))
    (hzero k x v hnonzero hbad)

/-- Existence form of the same nonempty open condition. -/
theorem radial_minrank (H : ℕ) (hH : 0 < H)
    (hm : H ≤ Fintype.card J) (hn : H ≤ Fintype.card C)
    (hR : H*(Fintype.card J+Fintype.card C-H) ≤ Fintype.card R) :
    ∃ Y : R → J → ℂ, ∃ Z : R → C → ℂ,
      ∀ M : Matrix J C ℂ, M.rank ≤ H →
        (∀ r,(∑ i,∑ j,M i j*Y r i*Z r j)=0) → M=0 := by
  obtain ⟨Q,hQ,hgood⟩ := radial_minrank_open (R:=R) H hH hm hn hR
  have hex : ∃ v : R × (J ⊕ C) → ℂ,eval v Q ≠ 0 := by
    by_contra! H
    apply hQ
    apply MvPolynomial.funext
    intro v
    rw [H v,map_zero]
  obtain ⟨v,hv⟩ := hex
  exact ⟨fun r i => v (r,.inl i),fun r j => v (r,.inr j),hgood v hv⟩

end

#print axioms chart_budget
#print axioms radial_minrank_open
#print axioms radial_minrank

end ResearchVerification.Friedland.AmbientMinrank
