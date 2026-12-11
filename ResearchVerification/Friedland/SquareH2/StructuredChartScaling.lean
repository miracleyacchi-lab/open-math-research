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
open scoped BigOperators Classical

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
    have H : rescale (markedWeight e) a u ∘ (Sigma.mk s)=
        rescale (rowWeight (J:=T s) (e s)) a (u ∘ (Sigma.mk s)) := by
      funext q
      rfl
    rw [H]
    exact row_scale (e s) (u ∘ Sigma.mk s) a i j
  · simp [MarkedBlockCharts.chart_off e s t i j he]

open ZeroCornerCharts in
def zeroWeight (w : Pattern U V x y z) : Param I J w → Bool :=
  Sum.elim (rowWeight w.e) (Sum.elim (rowWeight w.f)
    (Sum.elim (fun _ => true) (rowWeight w.h)))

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
  have h22 : (D22 (I:=I) (J:=J) w).map (eval v)=a • (D22 w).map (eval u) := by
    unfold D22
    rw [Matrix.map_add,Matrix.map_add,Matrix.map_mul,Matrix.map_mul,
      Matrix.map_sub,Matrix.map_mul,hH,hL,hR,h11,h12,h21]
    rw [Matrix.map_add,Matrix.map_add,Matrix.map_mul,Matrix.map_mul,
      Matrix.map_sub,Matrix.map_mul]
    simp only [Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_add]
  have hBR : ((Bp (I:=I) (J:=J) w)*ZeroCornerCharts.R w).map (eval v)=
      a • ((Bp w)*ZeroCornerCharts.R w).map (eval u) := by
    rw [Matrix.map_mul,hB,hR,Matrix.smul_mul,Matrix.map_mul]
  have hLC : ((L (I:=I) (J:=J) w)*Cp w).map (eval v)=
      a • ((L w)*Cp w).map (eval u) := by
    rw [Matrix.map_mul,hL,hC,Matrix.mul_smul,Matrix.map_mul]
  have hfull : (reordered (I:=I) (J:=J) w).map (eval v)=
      a • (reordered w).map (eval u) := by
    ext i j
    rcases i with i|i|i <;> rcases j with j|j|j
    all_goals simp only [reordered,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Sum.elim_inl,Sum.elim_inr,
      Matrix.zero_apply,map_zero,mul_zero]
    all_goals first
      | rfl
      | exact congrFun (congrFun hB _) _
      | exact congrFun (congrFun hC _) _
      | exact congrFun (congrFun hBR _) _
      | exact congrFun (congrFun hLC _) _
      | exact congrFun (congrFun h11 _) _
      | exact congrFun (congrFun h12 _) _
      | exact congrFun (congrFun h21 _) _
      | exact congrFun (congrFun h22 _) _
  ext i j
  exact congrFun (congrFun hfull
    (((Equiv.refl I).sumCongr (SelectedSchurPivot.split w.f).symm) i))
    (((Equiv.refl J).sumCongr (SelectedSchurPivot.split w.e).symm) j)

#print axioms row_scale
#print axioms marked_scale
#print axioms zero_scale

end ResearchVerification.Friedland.SquareH2.StructuredChartScaling
