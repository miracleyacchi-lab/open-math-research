import ResearchVerification.Friedland.SquareH2.NormalizedChartExclusion
import ResearchVerification.Friedland.SquareH2.MarkedSchurReconstruction

/-! Degree-one evaluation scaling of the affine structured rank
charts. Basis-coordinate coefficients are dimensionless and remain
fixed. Only actual basis entries and genuine core entries scale.
This is the necessary homogeneous-coordinate argument before
one parameter can be fixed to 1. -/

namespace ResearchVerification.Friedland.SquareH2.StructuredChartScaling

open Matrix MvPolynomial
open NormalizedChartExclusion
open scoped BigOperators Matrix Classical

variable {I J U V S : Type} {T : S → Type} {h x y z : ℕ}

def rowWeight (e : Fin h ↪ I) :
    AffineRowRankChart.Param (J:=J) e → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

theorem first_scale (e : Fin h ↪ I) (u : AffineRowRankChart.Param (J:=J) e → ℂ)
    (a : ℂ) (i : I) (l : Fin h) :
    eval (rescale (rowWeight e) a u) (AffineRowRankChart.first e i l)=
      eval u (AffineRowRankChart.first e i l) := by
  classical
  by_cases hi : i ∈ Set.range e
  · simp [AffineRowRankChart.first,hi]
  · simp [AffineRowRankChart.first,hi,rescale,rowWeight]

theorem second_scale (e : Fin h ↪ I) (u : AffineRowRankChart.Param (J:=J) e → ℂ)
    (a : ℂ) (l : Fin h) (j : J) :
    eval (rescale (rowWeight e) a u) (AffineRowRankChart.second e l j)=
      a*eval u (AffineRowRankChart.second e l j) := by
  simp [AffineRowRankChart.second,rescale,rowWeight]

theorem row_scale (e : Fin h ↪ I) (u : AffineRowRankChart.Param (J:=J) e → ℂ)
    (a : ℂ) (i : I) (j : J) :
    eval (rescale (rowWeight e) a u) (AffineRowRankChart.chart e i j)=
      a*eval u (AffineRowRankChart.chart e i j) := by
  simp only [AffineRowRankChart.chart,map_sum,map_mul,first_scale,second_scale,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

def markedWeight {d : S → ℕ} (e : MarkedBlockCharts.Pattern (T:=T) d) :
    MarkedBlockCharts.Param e → Bool :=
  fun a => rowWeight (e a.1) a.2

theorem marked_scale {d : S → ℕ} (e : MarkedBlockCharts.Pattern (T:=T) d)
    (u : MarkedBlockCharts.Param e → ℂ) (a : ℂ) :
    (MarkedBlockCharts.chart e).map (eval (rescale (markedWeight e) a u))=
      a • (MarkedBlockCharts.chart e).map (eval u) := by
  classical
  ext i j
  rcases i with ⟨s,i⟩
  rcases j with ⟨t,j⟩
  by_cases he : s=t
  · subst t
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
      MarkedBlockCharts.chart_diag,eval_rename]
    let emb : AffineRowRankChart.Param (J:=T s) (e s) → MarkedBlockCharts.Param e :=
      fun q => ⟨s,q⟩
    change eval (rescale (markedWeight e) a u ∘ emb) (AffineRowRankChart.chart (e s) i j)=
      a*eval (u ∘ emb) (AffineRowRankChart.chart (e s) i j)
    have H : rescale (markedWeight e) a u ∘ emb=
        rescale (rowWeight (J:=T s) (e s)) a (u ∘ emb) := by
      funext q
      rfl
    rw [H]
    exact row_scale (e s) (u ∘ emb) a i j
  · simp [MarkedBlockCharts.chart_off e s t i j he]

open ZeroCornerCharts in
def zeroWeight (w : Pattern U V x y z) : Param I J w → Bool :=
  Sum.elim (rowWeight w.e) (Sum.elim (rowWeight w.f)
    (Sum.elim (fun _ => true) (rowWeight w.h)))

set_option maxHeartbeats 2500000 in
open ZeroCornerCharts in
theorem zero_scale (w : Pattern U V x y z) (u : Param I J w → ℂ) (a : ℂ) :
    (chart w).map (eval (rescale (zeroWeight w) a u))=
      a • (chart w).map (eval u) := by
  classical
  let v := rescale (zeroWeight w) a u
  have hB : (Bp (I:=I) (J:=J) w).map (eval v)=a • (Bp w).map (eval u) := by
    ext i j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Bp,eval_rename]
    change eval (rescale (rowWeight w.e) a (u ∘ liftB w))
      (AffineRowRankChart.second w.e j i)=_
    exact second_scale w.e (u ∘ liftB w) a j i
  have hC : (Cp (I:=I) (J:=J) w).map (eval v)=a • (Cp w).map (eval u) := by
    ext i j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Cp,eval_rename]
    change eval (rescale (rowWeight w.f) a (u ∘ liftC w))
      (AffineRowRankChart.second w.f i j)=_
    exact second_scale w.f (u ∘ liftC w) a i j
  have hR : (ZeroCornerCharts.R (I:=I) (J:=J) w).map (eval v)=
      (ZeroCornerCharts.R w).map (eval u) := by
    ext i j
    simp [ZeroCornerCharts.R,v,rescale,zeroWeight,liftB,rowWeight]
  have hL : (L (I:=I) (J:=J) w).map (eval v)=(L w).map (eval u) := by
    ext i j
    simp [L,v,rescale,zeroWeight,liftC,rowWeight]
  have h11 : (D11 (I:=I) (J:=J) w).map (eval v)=a • (D11 w).map (eval u) := by
    ext i j
    simp [D11,v,rescale,zeroWeight]
  have h12 : (D12 (I:=I) (J:=J) w).map (eval v)=a • (D12 w).map (eval u) := by
    ext i j
    simp [D12,v,rescale,zeroWeight]
  have h21 : (D21 (I:=I) (J:=J) w).map (eval v)=a • (D21 w).map (eval u) := by
    ext i j
    simp [D21,v,rescale,zeroWeight]
  have hH : (H (I:=I) (J:=J) w).map (eval v)=a • (H w).map (eval u) := by
    ext i j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,H,eval_rename]
    change eval (rescale (rowWeight w.h) a (u ∘ liftH w))
      (AffineRowRankChart.chart w.h i j)=_
    exact row_scale w.h (u ∘ liftH w) a i j
  have hBe (i : I) (j : Fin x) : eval v (Bp w i j)=a*eval u (Bp w i j) :=
    congrFun (congrFun hB i) j
  have hCe (i : Fin y) (j : J) : eval v (Cp w i j)=a*eval u (Cp w i j) :=
    congrFun (congrFun hC i) j
  have hRe (i : Fin x) (j : Out w.e) :
      eval v (ZeroCornerCharts.R w i j)=eval u (ZeroCornerCharts.R w i j) :=
    congrFun (congrFun hR i) j
  have hLe (i : Out w.f) (j : Fin y) : eval v (L w i j)=eval u (L w i j) :=
    congrFun (congrFun hL i) j
  have h11e (i : Fin y) (j : Fin x) : eval v (D11 w i j)=a*eval u (D11 w i j) :=
    congrFun (congrFun h11 i) j
  have h12e (i : Fin y) (j : Out w.e) : eval v (D12 w i j)=a*eval u (D12 w i j) :=
    congrFun (congrFun h12 i) j
  have h21e (i : Out w.f) (j : Fin x) : eval v (D21 w i j)=a*eval u (D21 w i j) :=
    congrFun (congrFun h21 i) j
  have hHe (i : Out w.f) (j : Out w.e) : eval v (H w i j)=a*eval u (H w i j) :=
    congrFun (congrFun hH i) j
  have h12sum (i : Out w.f) (j : Out w.e) :
      (∑ k : Fin y,eval v (L w i k)*eval v (D12 w k j))=
        a*(∑ k : Fin y,eval u (L w i k)*eval u (D12 w k j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hLe,h12e]
    ring
  have h11sum (i : Out w.f) (j : Fin x) :
      (∑ k : Fin y,eval v (L w i k)*eval v (D11 w k j))=
        a*(∑ k : Fin y,eval u (L w i k)*eval u (D11 w k j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hLe,h11e]
    ring
  have hRsum (i : Out w.f) (j : Out w.e) :
      (∑ k : Fin x,(eval v (D21 w i k)-(∑ l : Fin y,eval v (L w i l)*eval v (D11 w l k)))*
        eval v (ZeroCornerCharts.R w k j))=
        a*(∑ k : Fin x,(eval u (D21 w i k)-(∑ l : Fin y,eval u (L w i l)*eval u (D11 w l k)))*
          eval u (ZeroCornerCharts.R w k j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [h21e,h11sum,hRe]
    ring
  have h22 (i : Out w.f) (j : Out w.e) : eval v (D22 w i j)=a*eval u (D22 w i j) := by
    change eval v (H w i j+(∑ k : Fin y,L w i k*D12 w k j)+
      ∑ k : Fin x,(D21 w i k-(∑ l : Fin y,L w i l*D11 w l k))*ZeroCornerCharts.R w k j)=
      a*eval u (H w i j+(∑ k : Fin y,L w i k*D12 w k j)+
      ∑ k : Fin x,(D21 w i k-(∑ l : Fin y,L w i l*D11 w l k))*ZeroCornerCharts.R w k j)
    simp only [map_add,map_sub,map_sum,map_mul,hHe,h12sum,hRsum]
    ring
  have hBR (i : I) (j : Out w.e) :
      eval v (((Bp (I:=I) (J:=J) w)*ZeroCornerCharts.R (I:=I) (J:=J) w : Matrix I (Out w.e) (MvPolynomial (Param I J w) ℂ)) i j)=
        a*eval u (((Bp (I:=I) (J:=J) w)*ZeroCornerCharts.R (I:=I) (J:=J) w : Matrix I (Out w.e) (MvPolynomial (Param I J w) ℂ)) i j) := by
    change eval v (∑ k : Fin x,Bp w i k*ZeroCornerCharts.R w k j)=
      a*eval u (∑ k : Fin x,Bp w i k*ZeroCornerCharts.R w k j)
    simp only [map_sum,map_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hBe,hRe]
    ring
  have hLC (i : Out w.f) (j : J) :
      eval v (((L (I:=I) (J:=J) w)*Cp (I:=I) (J:=J) w : Matrix (Out w.f) J (MvPolynomial (Param I J w) ℂ)) i j)=
        a*eval u (((L (I:=I) (J:=J) w)*Cp (I:=I) (J:=J) w : Matrix (Out w.f) J (MvPolynomial (Param I J w) ℂ)) i j) := by
    change eval v (∑ k : Fin y,L w i k*Cp w k j)=
      a*eval u (∑ k : Fin y,L w i k*Cp w k j)
    simp only [map_sum,map_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hLe,hCe]
    ring
  have hfull (i : I ⊕ (Fin y ⊕ Out w.f)) (j : J ⊕ (Fin x ⊕ Out w.e)) :
      eval v (reordered w i j)=a*eval u (reordered w i j) := by
    rcases i with i|i|i <;> rcases j with j|j|j
    · change eval v 0=a*eval u 0
      simp
    · exact hBe i j
    · exact hBR i j
    · exact hCe i j
    · exact h11e i j
    · exact h12e i j
    · exact hLC i j
    · exact h21e i j
    · exact h22 i j
  ext i j
  exact hfull (((Equiv.refl I).sumCongr (SelectedSchurPivot.split w.f).symm) i)
    (((Equiv.refl J).sumCongr (SelectedSchurPivot.split w.e).symm) j)

#print axioms row_scale
#print axioms marked_scale
#print axioms zero_scale

end ResearchVerification.Friedland.SquareH2.StructuredChartScaling
