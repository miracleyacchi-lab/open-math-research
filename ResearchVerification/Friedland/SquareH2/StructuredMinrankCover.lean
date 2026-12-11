import ResearchVerification.Friedland.SquareH2.StructuredChartScaling
import ResearchVerification.Friedland.PairIncidenceArithmetic

/-! Complete finite-cover candidate for the structured scalar
minrank gate of the square pair proof. The marked square is block
diagonal on the actual slope groups. A rank-size marked pivot
leaves a zero marked corner in its Schur complement, and only
two genuine adjoining rectangles are additional variables.

All charts represent a nonzero scalar multiple of the original
matrix after clearing the actual determinant. Weighted scaling
normalizes one true parameter to one; thus an external count equal
to the affine stratum bound is sufficient. -/

namespace ResearchVerification.Friedland.SquareH2.StructuredMinrankCover

open Matrix MvPolynomial
open scoped BigOperators Classical

variable {S U : Type} {T : S → Type} [Fintype S]
variable {H : ℕ}

abbrev Marked (T : S → Type) := Σ s,T s
abbrev Axis (T : S → Type) (U : Type) := Marked T ⊕ U

def pivotSize (d : S → Fin (H+1)) : ℕ := ∑ s,(d s).val

abbrev CorePattern (U : Type) (H : ℕ) :=
  Σ x : Fin (H+1),Σ y : Fin (H+1),Σ z : Fin (H+1),
    ZeroCornerCharts.Pattern U U x.val y.val z.val

abbrev Pattern (T : S → Type) (U : Type) (H : ℕ) :=
  Σ d : S → Fin (H+1),
    Σ _a : MarkedBlockCharts.Pattern (T:=T) (fun s => (d s).val),
      (Fin (pivotSize d) ↪ Marked T) ×
      ((Fin (pivotSize d) ↪ Marked T) × CorePattern U H)

abbrev c (w : Pattern T U H) := pivotSize w.1
abbrev mr (w : Pattern T U H) := w.2.2.1
abbrev mc (w : Pattern T U H) := w.2.2.2.1
abbrev core (w : Pattern T U H) := w.2.2.2.2
abbrev xrank (w : Pattern T U H) := (core w).1.val
abbrev yrank (w : Pattern T U H) := (core w).2.1.val
abbrev zrank (w : Pattern T U H) := (core w).2.2.1.val
abbrev localPattern (w : Pattern T U H) := (core w).2.2.2
abbrev MP (w : Pattern T U H) := MarkedBlockCharts.Param w.2.1
abbrev ZP (w : Pattern T U H) :=
  ZeroCornerCharts.Param (KernelPivotChart.Outside (mr w))
    (KernelPivotChart.Outside (mc w)) (localPattern w)

abbrev Param (w : Pattern T U H) :=
  MP w ⊕ ((Fin (c w) × U) ⊕ ((U × Fin (c w)) ⊕ ZP w))

instance coreFinite [Finite U] (x y z : ℕ) :
    Finite (ZeroCornerCharts.Pattern U U x y z) := by
  classical
  let f (w : ZeroCornerCharts.Pattern U U x y z) :
      (Fin x ↪ U) × (Σ b : Fin y ↪ U,Fin z ↪ KernelPivotChart.Outside b) :=
    (w.e,⟨w.f,w.h⟩)
  apply Finite.of_injective f
  intro a b he
  cases a
  cases b
  simp only [f,Prod.mk.injEq,Sigma.mk.injEq] at he
  aesop

noncomputable instance [∀ s,Fintype (T s)] [Fintype U] :
    Fintype (Pattern T U H) := Fintype.ofFinite _

noncomputable instance [∀ s,Fintype (T s)] [Fintype U]
    (w : Pattern T U H) : Fintype (Param w) := Fintype.ofFinite _

def markedLift (w : Pattern T U H) : MP w → Param w := Sum.inl
def residualLift (w : Pattern T U H) : ZP w → Param w :=
  fun a => .inr (.inr (.inr a))

noncomputable def Q (w : Pattern T U H) :
    Matrix (Marked T) (Marked T) (MvPolynomial (Param w) ℂ) :=
  fun i j => rename (markedLift w) (MarkedBlockCharts.chart w.2.1 i j)

noncomputable def Xrect (w : Pattern T U H) :
    Matrix (Fin (c w)) U (MvPolynomial (Param w) ℂ) :=
  fun i j => X (.inr (.inl (i,j)))

noncomputable def Yrect (w : Pattern T U H) :
    Matrix U (Fin (c w)) (MvPolynomial (Param w) ℂ) :=
  fun i j => X (.inr (.inr (.inl (i,j))))

noncomputable def Z (w : Pattern T U H) :
    Matrix (KernelPivotChart.Outside (mr w) ⊕ U)
      (KernelPivotChart.Outside (mc w) ⊕ U) (MvPolynomial (Param w) ℂ) :=
  fun i j => rename (residualLift w) (ZeroCornerCharts.chart (localPattern w) i j)

noncomputable def chart (w : Pattern T U H) :
    Matrix (Axis T U) (Axis T U) (MvPolynomial (Param w) ℂ) :=
  MarkedSchurReconstruction.numerator (Q w) (mr w) (mc w)
    (Xrect w) (Yrect w) (Z w)

def weight (w : Pattern T U H) : Param w → Bool :=
  Sum.elim (StructuredChartScaling.markedWeight w.2.1)
    (Sum.elim (fun _ => true) (Sum.elim (fun _ => true)
      (StructuredChartScaling.zeroWeight (localPattern w))))

theorem scale (w : Pattern T U H) (v : Param w → ℂ) (a : ℂ) :
    (chart w).map (eval (NormalizedChartExclusion.rescale (weight w) a v))=
      a^(c w+1) • (chart w).map (eval v) := by
  apply MarkedSchurReconstruction.numerator_scale
  · ext i j
    simp only [Q,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,eval_rename]
    have H := StructuredChartScaling.marked_scale w.2.1 (v ∘ markedLift w) a
    exact congrFun (congrFun H i) j
  · ext i j
    simp [Xrect,NormalizedChartExclusion.rescale,weight]
  · ext i j
    simp [Yrect,NormalizedChartExclusion.rescale,weight]
  · ext i j
    simp only [Z,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,eval_rename]
    have H := StructuredChartScaling.zero_scale (localPattern w) (v ∘ residualLift w) a
    exact congrFun (congrFun H i) j

def carrier (M : Matrix (Axis T U) (Axis T U) ℂ) : Prop :=
  (∀ (i j : Marked T),i.1 ≠ j.1 → M (.inl i) (.inl j)=0) ∧
    (∀ i : Marked T,M (.inl i) (.inl i)=0)

omit [Fintype S] in
theorem marked_zero_of_singleton [∀ s,Fintype (T s)]
    (M : Matrix (Axis T U) (Axis T U) ℂ) (hM : carrier M)
    (hG : ∀ s,Fintype.card (T s) ≤ 1) :
    MarkedSchurReconstruction.marked M=0 := by
  classical
  ext i j
  rcases i with ⟨s,i⟩
  rcases j with ⟨t,j⟩
  by_cases he : s=t
  · subst t
    have hj : i=j := Fintype.card_le_one_iff.mp (hG s) i j
    subst j
    exact hM.2 ⟨s,i⟩
  · exact hM.1 ⟨s,i⟩ ⟨t,j⟩ he

def cost (k u G c x y z : ℕ) : ℕ :=
  (2*G-1)*c+2*c*u+
    x*(k-c+u-x)+y*(k-c+u-y)+
    (y*x+y*(u-x)+(u-y)*x)+z*((u-y)+(u-x)-z)

/-- No original parameter is counted twice. The rank of the
marked square is represented by the actual sum c. -/
theorem card_le [∀ s,Fintype (T s)] [Fintype U]
    (w : Pattern T U H) (G : ℕ)
    (hG : ∀ s,Fintype.card (T s) ≤ G) :
    Nat.card (Param w) ≤ cost (Fintype.card (Marked T)) (Fintype.card U)
      G (c w) (xrank w) (yrank w) (zrank w) := by
  classical
  have hM := MarkedBlockCharts.card_bound w.2.1 G hG
  have hZ := ZeroCornerCharts.card_param
    (I:=KernelPivotChart.Outside (mr w)) (J:=KernelPivotChart.Outside (mc w))
    (localPattern w)
  -- Normalize the instance-sensitive Fintype counts through Nat.card.
  have hR : Nat.card (KernelPivotChart.Outside (mr w)) =
      Nat.card (Marked T)-c w := by
    simpa only [← Nat.card_eq_fintype_card] using
      (MultiRadialFiniteCover.outside_card (mr w))
  have hC : Nat.card (KernelPivotChart.Outside (mc w)) =
      Nat.card (Marked T)-c w := by
    simpa only [← Nat.card_eq_fintype_card] using
      (MultiRadialFiniteCover.outside_card (mc w))
  have hMU : Nat.card (Marked T)=Fintype.card (Marked T) := Nat.card_eq_fintype_card
  have hUU : Nat.card U=Fintype.card U := Nat.card_eq_fintype_card
  simp only [← Nat.card_eq_fintype_card] at hZ
  rw [hR,hC,hMU,hUU] at hZ
  change Nat.card (MP w) ≤ (2*G-1)*c w at hM
  change Nat.card (ZP w)=_ at hZ
  have hP : Nat.card (Param w)=Nat.card (MP w)+
      (c w*Nat.card U+(Nat.card U*c w+Nat.card (ZP w))) := by
    change Nat.card (MP w ⊕ ((Fin (c w) × U) ⊕
      ((U × Fin (c w)) ⊕ ZP w)))=_
    simp only [Nat.card_sum,Nat.card_prod,Nat.card_fin]
  have hsum : Fintype.card U+(Fintype.card (Marked T)-c w)=
      Fintype.card (Marked T)-c w+Fintype.card U := Nat.add_comm _ _
  have hZ' : Nat.card (ZP w) =
      xrank w*(Fintype.card (Marked T)-c w+Fintype.card U-xrank w)+
      yrank w*(Fintype.card (Marked T)-c w+Fintype.card U-yrank w)+
      (yrank w*xrank w+yrank w*(Fintype.card U-xrank w)+
        (Fintype.card U-yrank w)*xrank w)+
      zrank w*((Fintype.card U-yrank w)+(Fintype.card U-xrank w)-zrank w) := by
    change Nat.card (ZP w)=_ at hZ
    simpa only [hsum] using hZ
  have hP' : Nat.card (Param w)=Nat.card (MP w)+
      (c w*Fintype.card U+(Fintype.card U*c w+Nat.card (ZP w))) := by
    simpa only [hUU] using hP
  calc
    Nat.card (Param w) = Nat.card (MP w)+
        (c w*Fintype.card U+(Fintype.card U*c w+Nat.card (ZP w))) := hP'
    _ ≤ (2*G-1)*c w+
        (c w*Fintype.card U+(Fintype.card U*c w+Nat.card (ZP w))) :=
      Nat.add_le_add_right hM _
    _ = cost (Fintype.card (Marked T)) (Fintype.card U)
        G (c w) (xrank w) (yrank w) (zrank w) := by
      rw [hZ']
      unfold cost
      ring

set_option maxHeartbeats 4000000 in
/-- Reconstruct from already selected charts. Keeping the pattern abstract
avoids unfolding concrete rank choices while checking the four evaluated
matrices. The four premises refer to the actual marked and residual blocks. -/
private theorem recover_of_charts [∀ s,Fintype (T s)] [Fintype U]
    (w : Pattern T U H) (M : Matrix (Axis T U) (Axis T U) ℂ)
    (vm : MP w → ℂ) (vz : ZP w → ℂ)
    (hm : ∀ i j,eval vm (MarkedBlockCharts.chart w.2.1 i j)=
      MarkedSchurReconstruction.marked M i j)
    (hz : ∀ i j,eval vz (ZeroCornerCharts.chart (localPattern w) i j)=
      MarkedSchurReconstruction.residual M (mr w) (mc w) i j)
    (hd : ((MarkedSchurReconstruction.marked M).submatrix (mr w) (mc w)).det ≠ 0) :
    ∃ v : Param w → ℂ,
      (chart w).map (eval v)=
        ((MarkedSchurReconstruction.marked M).submatrix (mr w) (mc w)).det • M := by
  classical
  let v : Param w → ℂ := Sum.elim vm
    (Sum.elim (fun a => MarkedSchurReconstruction.Xof M (mr w) a.1 a.2)
      (Sum.elim (fun a => MarkedSchurReconstruction.Yof M (mc w) a.1 a.2) vz))
  have hvM : v ∘ markedLift w=vm := rfl
  have hvZ : v ∘ residualLift w=vz := rfl
  have hQ : (Q w).map (eval v)=MarkedSchurReconstruction.marked M := by
    ext i j
    change eval v (rename (markedLift w) (MarkedBlockCharts.chart w.2.1 i j))=_
    rw [eval_rename,hvM]
    exact hm i j
  have hX : (Xrect w).map (eval v)=MarkedSchurReconstruction.Xof M (mr w) := by
    ext i j
    change eval v (X (.inr (.inl (i,j))))=v (.inr (.inl (i,j)))
    exact eval_X _
  have hY : (Yrect w).map (eval v)=MarkedSchurReconstruction.Yof M (mc w) := by
    ext i j
    change eval v (X (.inr (.inr (.inl (i,j)))))=v (.inr (.inr (.inl (i,j))))
    exact eval_X _
  have hZ : (Z w).map (eval v)=MarkedSchurReconstruction.residual M (mr w) (mc w) := by
    ext i j
    change eval v (rename (residualLift w) (ZeroCornerCharts.chart (localPattern w) i j))=_
    rw [eval_rename,hvZ]
    exact hz i j
  exact ⟨v,MarkedSchurReconstruction.recovers (Q w) (mr w) (mc w)
    (Xrect w) (Yrect w) (Z w) v M hQ hX hY hZ hd⟩

/-! The desktop verifier hit its heartbeat budget while checking the
monolithic dependent chart witness. Separate actual marked data, abstract
zero-corner data, and reconstruction into opaque theorem boundaries. -/

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem marked_data [∀ s,Fintype (T s)] [Fintype U]
    (M : Matrix (Axis T U) (Axis T U) ℂ) (hM : carrier M) (hr : M.rank ≤ H) :
    ∃ (d : S → Fin (H+1))
      (em : MarkedBlockCharts.Pattern (T:=T) (fun s => (d s).val))
      (vm : MarkedBlockCharts.Param em → ℂ)
      (r e : Fin (pivotSize d) ↪ Marked T),
      (MarkedSchurReconstruction.marked M).rank=pivotSize d ∧
      ((MarkedSchurReconstruction.marked M).submatrix r e).det ≠ 0 ∧
      ∀ i j,eval vm (MarkedBlockCharts.chart em i j)=
        MarkedSchurReconstruction.marked M i j := by
  classical
  let A := MarkedSchurReconstruction.marked M
  let As (s : S) : Matrix (T s) (T s) ℂ := A.submatrix (Sigma.mk s) (Sigma.mk s)
  have hA : A=Matrix.blockDiagonal' As := by
    ext i j
    rcases i with ⟨s,i⟩
    rcases j with ⟨t,j⟩
    by_cases he : s=t
    · subst t
      rw [Matrix.blockDiagonal'_apply_eq]
      rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ he]
      exact hM.1 ⟨s,i⟩ ⟨t,j⟩ he
  have hRankA : A.rank ≤ M.rank := Matrix.rank_submatrix_le _ _ _
  let d (s : S) : Fin (H+1) :=
    ⟨(As s).rank,Nat.lt_succ_of_le
      ((Matrix.rank_submatrix_le A (Sigma.mk s) (Sigma.mk s)).trans (hRankA.trans hr))⟩
  have hc : A.rank=pivotSize d := by
    rw [hA,MarkedBlockCharts.rank_eq]
    rfl
  obtain ⟨em,vm,hm⟩ := MarkedBlockCharts.covers As
  obtain ⟨r,e,hd⟩ := RankPivotSelection.exists_minor A (pivotSize d) hc.ge
  refine ⟨d,em,vm,r,e,hc,hd,?_⟩
  intro i j
  exact (hm i j).trans (congrFun (congrFun hA i) j).symm

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem core_data {I J : Type} [Fintype I] [Fintype J] [Fintype U]
    (p : ℕ) (B : Matrix I U ℂ) (C : Matrix U J ℂ) (E : Matrix U U ℂ)
    (hcap : p+(Matrix.fromBlocks (0 : Matrix I J ℂ) B C E).rank ≤ H) :
    ∃ (q : CorePattern U H)
      (vz : ZeroCornerCharts.Param I J q.2.2.2 → ℂ),
      p+q.1.val+q.2.1.val+q.2.2.1.val=
        p+(Matrix.fromBlocks (0 : Matrix I J ℂ) B C E).rank ∧
      q.1.val ≤ Fintype.card I ∧ q.1.val ≤ Fintype.card U ∧
      q.2.1.val ≤ Fintype.card J ∧ q.2.1.val ≤ Fintype.card U ∧
      q.2.2.1.val ≤ Fintype.card U-q.1.val ∧
      q.2.2.1.val ≤ Fintype.card U-q.2.1.val ∧
      ∀ i j,eval vz (ZeroCornerCharts.chart q.2.2.2 i j)=
        (Matrix.fromBlocks (0 : Matrix I J ℂ) B C E) i j := by
  classical
  obtain ⟨z,wz,vz,hrz,hzu,hzv,hvz⟩ := ZeroCornerCharts.covers_bounded B C E
  have hx : B.transpose.rank=B.rank := Matrix.rank_transpose _
  have hsum : p+B.transpose.rank+C.rank+z=
      p+(Matrix.fromBlocks (0 : Matrix I J ℂ) B C E).rank := by
    rw [hrz,hx]
    omega
  have hlim := hsum.trans_le hcap
  let ix : Fin (H+1) := ⟨B.transpose.rank,by omega⟩
  let iy : Fin (H+1) := ⟨C.rank,by omega⟩
  let iz : Fin (H+1) := ⟨z,by omega⟩
  exact ⟨⟨ix,iy,iz,wz⟩,vz,hsum,B.transpose.rank_le_card_width,
    B.transpose.rank_le_card_height,C.rank_le_card_width,C.rank_le_card_height,
    hzv,hzu,hvz⟩

/-! Keep the residual matrix itself abstract, not only its pivot size.
No Schur expression occurs in the block decomposition or the dependent
chart witness below. -/

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem core_data_of_zero_corner {I J : Type}
    [Fintype I] [Fintype J] [Fintype U]
    (p : ℕ) (D : Matrix (I ⊕ U) (J ⊕ U) ℂ)
    (hzero : ∀ i j, D (.inl i) (.inl j)=0)
    (hcap : p+D.rank ≤ H) :
    ∃ (q : CorePattern U H)
      (vz : ZeroCornerCharts.Param I J q.2.2.2 → ℂ),
      p+q.1.val+q.2.1.val+q.2.2.1.val=p+D.rank ∧
      q.1.val ≤ Fintype.card I ∧ q.1.val ≤ Fintype.card U ∧
      q.2.1.val ≤ Fintype.card J ∧ q.2.1.val ≤ Fintype.card U ∧
      q.2.2.1.val ≤ Fintype.card U-q.1.val ∧
      q.2.2.1.val ≤ Fintype.card U-q.2.1.val ∧
      ∀ i j,eval vz (ZeroCornerCharts.chart q.2.2.2 i j)=D i j := by
  classical
  let B : Matrix I U ℂ := D.submatrix Sum.inl Sum.inr
  let C : Matrix U J ℂ := D.submatrix Sum.inr Sum.inl
  let E : Matrix U U ℂ := D.submatrix Sum.inr Sum.inr
  have hD : D=Matrix.fromBlocks (0 : Matrix I J ℂ) B C E := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hzero i j
      | inr j => rfl
    | inr i =>
      cases j <;> rfl
  have hRank := congrArg (fun A : Matrix (I ⊕ U) (J ⊕ U) ℂ => p+A.rank) hD.symm
  obtain ⟨q,vz,hsum,hBx,hBy,hCx,hCy,hzx,hzy,hvz⟩ :=
    core_data (H:=H) p B C E (hRank.trans_le hcap)
  refine ⟨q,vz,hsum.trans hRank,hBx,hBy,hCx,hCy,hzx,hzy,?_⟩
  intro i j
  exact (hvz i j).trans (congrFun (congrFun hD i) j).symm

/-! Separate Schur data at an abstract pivot size from the dependent
marked chart. Keep the final reconstruction at an abstract pattern. -/

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem schur_core_data [∀ s,Fintype (T s)] [Fintype U]
    (M : Matrix (Axis T U) (Axis T U) ℂ) (hr : M.rank ≤ H)
    (p : ℕ) (r e : Fin p ↪ Marked T)
    (hc : (MarkedSchurReconstruction.marked M).rank=p)
    (hd : ((MarkedSchurReconstruction.marked M).submatrix r e).det ≠ 0) :
    ∃ (q : CorePattern U H)
      (vz : ZeroCornerCharts.Param (KernelPivotChart.Outside r)
        (KernelPivotChart.Outside e) q.2.2.2 → ℂ),
      p+q.1.val+q.2.1.val+q.2.2.1.val=M.rank ∧
      q.1.val ≤ Fintype.card (Marked T)-p ∧ q.1.val ≤ Fintype.card U ∧
      q.2.1.val ≤ Fintype.card (Marked T)-p ∧ q.2.1.val ≤ Fintype.card U ∧
      q.2.2.1.val ≤ Fintype.card U-q.1.val ∧
      q.2.2.1.val ≤ Fintype.card U-q.2.1.val ∧
      ∀ i j,eval vz (ZeroCornerCharts.chart q.2.2.2 i j)=
        MarkedSchurReconstruction.residual M r e i j := by
  classical
  let D : Matrix (KernelPivotChart.Outside r ⊕ U)
      (KernelPivotChart.Outside e ⊕ U) ℂ :=
    MarkedSchurReconstruction.residual M r e
  have hD₀ : ∀ i j,D (.inl i) (.inl j)=0 :=
    MarkedSchurReconstruction.residual_corner M r e hd hc
  have htotal : M.rank=p+D.rank :=
    MarkedSchurReconstruction.rank_eq M r e hd
  have hcap : p+D.rank ≤ H := htotal.symm.le.trans hr
  obtain ⟨q,vz,hsum,hBx,hBy,hCx,hCy,hzx,hzy,hvz⟩ :=
    core_data_of_zero_corner (H:=H) p D hD₀ hcap
  have hR : Nat.card (KernelPivotChart.Outside r)=
      Nat.card (Marked T)-p := by
    simpa only [← Nat.card_eq_fintype_card] using
      (MultiRadialFiniteCover.outside_card r)
  have hE : Nat.card (KernelPivotChart.Outside e)=
      Nat.card (Marked T)-p := by
    simpa only [← Nat.card_eq_fintype_card] using
      (MultiRadialFiniteCover.outside_card e)
  have hBx' : q.1.val ≤ Fintype.card (Marked T)-p := by
    rw [← Nat.card_eq_fintype_card,hR,Nat.card_eq_fintype_card] at hBx
    exact hBx
  have hCx' : q.2.1.val ≤ Fintype.card (Marked T)-p := by
    rw [← Nat.card_eq_fintype_card,hE,Nat.card_eq_fintype_card] at hCx
    exact hCx
  exact ⟨q,vz,hsum.trans htotal.symm,hBx',hBy,hCx',hCy,hzx,hzy,hvz⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem assemble_cover [∀ s,Fintype (T s)] [Fintype U]
    (w : Pattern T U H) (M : Matrix (Axis T U) (Axis T U) ℂ)
    (vm : MP w → ℂ) (vz : ZP w → ℂ)
    (hm : ∀ i j,eval vm (MarkedBlockCharts.chart w.2.1 i j)=
      MarkedSchurReconstruction.marked M i j)
    (hz : ∀ i j,eval vz (ZeroCornerCharts.chart (localPattern w) i j)=
      MarkedSchurReconstruction.residual M (mr w) (mc w) i j)
    (hd : ((MarkedSchurReconstruction.marked M).submatrix (mr w) (mc w)).det ≠ 0)
    (hc : (MarkedSchurReconstruction.marked M).rank=c w)
    (hsum : c w+xrank w+yrank w+zrank w=M.rank)
    (hBx : xrank w ≤ Fintype.card (Marked T)-c w)
    (hBy : xrank w ≤ Fintype.card U)
    (hCx : yrank w ≤ Fintype.card (Marked T)-c w)
    (hCy : yrank w ≤ Fintype.card U)
    (hzx : zrank w ≤ Fintype.card U-xrank w)
    (hzy : zrank w ≤ Fintype.card U-yrank w) :
    ∃ (w : Pattern T U H) (v : Param w → ℂ) (a : ℂ),
      a ≠ 0 ∧
      c w+xrank w+yrank w+zrank w=M.rank ∧
      (MarkedSchurReconstruction.marked M).rank=c w ∧
      c w ≤ Fintype.card (Marked T) ∧
      xrank w ≤ Fintype.card (Marked T)-c w ∧ xrank w ≤ Fintype.card U ∧
      yrank w ≤ Fintype.card (Marked T)-c w ∧ yrank w ≤ Fintype.card U ∧
      zrank w ≤ Fintype.card U-xrank w ∧ zrank w ≤ Fintype.card U-yrank w ∧
      (chart w).map (eval v)=a • M := by
  classical
  obtain ⟨v,hrep⟩ := recover_of_charts w M vm vz hm hz hd
  have hrC : c w ≤ Fintype.card (Marked T) := by
    rw [← hc]
    exact (MarkedSchurReconstruction.marked M).rank_le_card_width
  exact ⟨w,v,((MarkedSchurReconstruction.marked M).submatrix (mr w) (mc w)).det,
    hd,hsum,hc,hrC,hBx,hBy,hCx,hCy,hzx,hzy,hrep⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem residual_cover [∀ s,Fintype (T s)] [Fintype U]
    (M : Matrix (Axis T U) (Axis T U) ℂ) (hr : M.rank ≤ H)
    (d : S → Fin (H+1))
    (em : MarkedBlockCharts.Pattern (T:=T) (fun s => (d s).val))
    (vm : MarkedBlockCharts.Param em → ℂ)
    (r e : Fin (pivotSize d) ↪ Marked T)
    (hc : (MarkedSchurReconstruction.marked M).rank=pivotSize d)
    (hd : ((MarkedSchurReconstruction.marked M).submatrix r e).det ≠ 0)
    (hm : ∀ i j,eval vm (MarkedBlockCharts.chart em i j)=
      MarkedSchurReconstruction.marked M i j) :
    ∃ (w : Pattern T U H) (v : Param w → ℂ) (a : ℂ),
      a ≠ 0 ∧
      c w+xrank w+yrank w+zrank w=M.rank ∧
      (MarkedSchurReconstruction.marked M).rank=c w ∧
      c w ≤ Fintype.card (Marked T) ∧
      xrank w ≤ Fintype.card (Marked T)-c w ∧ xrank w ≤ Fintype.card U ∧
      yrank w ≤ Fintype.card (Marked T)-c w ∧ yrank w ≤ Fintype.card U ∧
      zrank w ≤ Fintype.card U-xrank w ∧ zrank w ≤ Fintype.card U-yrank w ∧
      (chart w).map (eval v)=a • M := by
  classical
  obtain ⟨q,vz,hsum,hBx,hBy,hCx,hCy,hzx,hzy,hResidual⟩ :=
    schur_core_data (H:=H) M hr (pivotSize d) r e hc hd
  let w : Pattern T U H := ⟨d,em,r,e,q⟩
  exact assemble_cover w M vm vz hm hResidual hd hc hsum hBx hBy hCx hCy hzx hzy

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
/-- Cover an actual matrix by its actual marked block ranks,
rank-size pivot and residual strips. No freely chosen
nonexistent Schur coefficients are used. -/
theorem covers [∀ s,Fintype (T s)] [Fintype U]
    (M : Matrix (Axis T U) (Axis T U) ℂ) (hM : carrier M) (hr : M.rank ≤ H) :
    ∃ (w : Pattern T U H) (v : Param w → ℂ) (a : ℂ),
      a ≠ 0 ∧
      c w+xrank w+yrank w+zrank w=M.rank ∧
      (MarkedSchurReconstruction.marked M).rank=c w ∧
      c w ≤ Fintype.card (Marked T) ∧
      xrank w ≤ Fintype.card (Marked T)-c w ∧ xrank w ≤ Fintype.card U ∧
      yrank w ≤ Fintype.card (Marked T)-c w ∧ yrank w ≤ Fintype.card U ∧
      zrank w ≤ Fintype.card U-xrank w ∧ zrank w ≤ Fintype.card U-yrank w ∧
      (chart w).map (eval v)=a • M := by
  classical
  obtain ⟨d,em,vm,r,e,hc,hd,hm⟩ := marked_data M hM hr
  exact residual_cover M hr d em vm r e hc hd hm

set_option maxHeartbeats 4000000 in
/-- Explicit finite affine-stratum budget, exactly the original
structured proof's maximum, written as a universal inequality.
The normalized cover allows E equal to this bound. -/
theorem radial_open [∀ s,Fintype (T s)] [Fintype U]
    {R : Type} [Fintype R] (G : ℕ) (hG : ∀ s,Fintype.card (T s) ≤ G)
    (hAxis : Nonempty (Axis T U))
    (hb : ∀ c x y z : ℕ,c+x+y+z ≤ H →
      c ≤ Fintype.card (Marked T) → (G=1 → c=0) →
      x ≤ Fintype.card (Marked T)-c → x ≤ Fintype.card U →
      y ≤ Fintype.card (Marked T)-c → y ≤ Fintype.card U →
      z ≤ Fintype.card U-x → z ≤ Fintype.card U-y →
      cost (Fintype.card (Marked T)) (Fintype.card U) G c x y z ≤ Fintype.card R) :
    ∃ P : MvPolynomial (R × (Axis T U ⊕ Axis T U)) ℂ,P ≠ 0 ∧
      ∀ v : R × (Axis T U ⊕ Axis T U) → ℂ,eval v P ≠ 0 →
        ∀ M : Matrix (Axis T U) (Axis T U) ℂ,carrier M → M.rank ≤ H →
          (∀ r,(∑ i,∑ j,M i j*v (r,.inl i)*v (r,.inr j))=0) → M=0 := by
  classical
  let K := {w : Pattern T U H // Nat.card (Param w) ≤ Fintype.card R}
  let : Fintype K := Fintype.ofFinite _
  let C₀ : Set (Matrix (Axis T U) (Axis T U) ℂ) :=
    {M | carrier M ∧ M.rank ≤ H}
  have hdim (w : K) : Fintype.card (Param w.val) ≤ Fintype.card R := by
    rw [← Nat.card_eq_fintype_card]
    exact w.property
  have hcover (M : Matrix (Axis T U) (Axis T U) ℂ) (hM : M ∈ C₀) (hn : M ≠ 0) :
      ∃ (w : K) (u : Param w.val → ℂ) (q : Param w.val) (a : ℂ),
        u q=1 ∧ a ≠ 0 ∧ ∀ i j,eval u (chart w.val i j)=a*M i j := by
    obtain ⟨w,v,a,ha,hr,hrmarked,hc,hx,hxu,hy,hyu,hzx,hzy,he⟩ := covers M hM.1 hM.2
    have hc0 : G=1 → c w=0 := by
      intro hg
      have hz := marked_zero_of_singleton M hM.1 (fun s => hg ▸ hG s)
      rw [hz,Matrix.rank_zero] at hrmarked
      exact hrmarked.symm
    have hcard : Nat.card (Param w) ≤ Fintype.card R :=
      (card_le w G hG).trans (hb _ _ _ _ (hr.trans_le hM.2) hc hc0 hx hxu hy hyu hzx hzy)
    have hentry : ∃ i j,eval v (chart w i j) ≠ 0 := by
      by_contra! h
      apply hn
      ext i j
      have H := congrFun (congrFun he i) j
      change eval v (chart w i j)=a*M i j at H
      rw [h i j] at H
      exact (mul_eq_zero.mp H.symm).resolve_left ha
    have hs (b : ℂ) (x : Param w → ℂ) (i j : Axis T U) :
        eval (NormalizedChartExclusion.rescale (weight w) b x) (chart w i j)=
          b^(c w+1)*eval x (chart w i j) :=
      congrFun (congrFun (scale w x b) i) j
    obtain ⟨q,u,b,hq,hb,hrep⟩ := NormalizedChartExclusion.normalize_weighted
      (chart w) (weight w) (c w+1) (by omega) hs v hentry
    refine ⟨⟨w,hcard⟩,u,q,b*a,hq,mul_ne_zero hb ha,?_⟩
    intro i j
    rw [hrep i j]
    have H := congrFun (congrFun he i) j
    change eval v (chart w i j)=a*M i j at H
    rw [H,mul_assoc]
  obtain ⟨P,hP,hgood⟩ := NormalizedChartExclusion.exclusion (R:=R)
    (fun w : K => Param w.val) (fun w => chart w.val) C₀ hAxis hdim hcover
  exact ⟨P,hP,fun v hv M hM hr hrad => hgood v hv M ⟨hM,hr⟩ hrad⟩

#print axioms card_le
#print axioms covers
#print axioms radial_open

end ResearchVerification.Friedland.SquareH2.StructuredMinrankCover
