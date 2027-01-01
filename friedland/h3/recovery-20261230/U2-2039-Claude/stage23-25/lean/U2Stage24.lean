import U2Stage23
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.PaperPencil RectangularH3.SharedSpine
open Matrix Module Submodule MvPolynomial
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000
noncomputable section

variable {b c r μ p₀ w p : ℕ}

local instance (a b r : ℕ) : Fintype (MarkPairArm a b r) := by
  unfold MarkPairArm
  infer_instance

theorem quotientGap {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {P₀ Z : Submodule ℂ V} {d : ℕ} (le : P₀≤Z)
    (small : finrank ℂ P₀≤c) (large : c+14+d<finrank ℂ Z) :
    15+d ≤ finrank ℂ (Z ⧸ (P₀.comap Z.subtype)) := by
  have x:=(P₀.comap Z.subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe le).finrank_eq] at x
  omega

/-- A simultaneous physical record from the same high peak. It must
    realize every specified nonvanishing test on the kernel layer. -/
def actual24 (b c r μ p₀ w p : ℕ) : Prop :=
  let O := Fin (r-c)
  let V := Fin (8*b-r)
  ∀ q:MvPolynomial (PaperRawPairVars1716 8 b r O ⊕ PaperRawFVars1716 8 b r) ℂ,
    paperKernelHit1550 (paperRawKernelPoly1716 8 b r O) μ q →
    ∃ (u:PaperRawPairVars1716 8 b r O→ℂ) (F:PaperRawFVars1716 8 b r→ℂ)
      (N:Matrix (Fin 8 × Fin b) V ℂ) (k:ℕ),
      eval (Sum.elim u F) q ≠ 0 ∧ paperRawPairLayer1716 μ u F ∧
      paperRawSupportRank1716 u F=p₀ ∧ (∀ i,paperRawOwnerRank1716 u F i=w) ∧
      Function.Injective N.mulVec ∧
      LinearMap.range N.mulVecLin=LinearMap.ker (highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).mulVecLin ∧
      let K (i:Fin r) := LinearMap.ker ((rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N).mulVecLin
      let T (i:Fin r) := Nᵀ*paperRawArms2135 u i
      ∃ f:∀ i,K i, paperPhysicalLayer2135 K T k p₀ (fun _=>w) (paperRawGamma1716 u) f ∧
        N*paperLabelMatrix2135 K f=paperLiteralSupport1550 F ∧
        ∃ (n:ℕ) (R:Matrix V (Fin n) ℂ),
          LinearMap.range R.mulVecLin = paperPhysicalS2135 T (paperLabelMatrix2135 K f) ∧
          let P₀ := LinearMap.range (paperLabelMatrix2135 K f).mulVecLin
          let Z := LinearMap.ker Rᵀ.mulVecLin
          P₀ ≤ Z ∧ finrank ℂ P₀ = p₀ ∧ finrank ℂ Z = p ∧
          15+(3*b-(8*b-r)) ≤ finrank ℂ (Z ⧸ (P₀.comap Z.subtype))

theorem actualGap (hr:0<r) (rb:r≤8*b) (cr:c≤r) (room:8*b-r+(5+1)≤r)
    (bad:¬GridSpan 8 b c r) (hyp:expanded23 b c r μ p₀ w p) (pc:p₀≤c)
    (big:c+14+(3*b-(8*b-r))<p) : actual24 b c r μ p₀ w p := by
  classical
  obtain ⟨cap,peak,mx,fix,ub,att⟩:=hyp
  let empty:Fin 0↪Fin r:=⟨Fin.elim0,fun v=>Fin.elim0 v⟩
  obtain ⟨ua,Fa,la',ea⟩:=att
  obtain ⟨dq,dqH,read⟩:=paper_empty_subset_kernel_guard_for_enlarged_dimension (m:=mx 0)
    (a:=8) (b:=b) (r:=r) (O:=Fin (r-c)) (mu:=μ) (fun u F hy=>ub u F hy 0 empty)
    ⟨ua,Fa,la',ea 0 empty⟩
  obtain ⟨nu,p',w',cap',pk,_,allq⟩:=paper_actual_kernel_peak_negative_49_rows0031 (t:=5) hr rb cr room bad
  obtain ⟨rfl,rfl,rfl⟩:=high_peaks_agree_across_genuine_layers2227 hr peak pk cap cap'
  intro q hq
  have both:=paper_actual_kernel_test_product1550 _ _ cap q dq hq dqH
  obtain ⟨u,N,F,k,pass,layer,orig,rW,inj,rad,f,hf,lift,n,R0,same,_,_⟩:=allq _ both
  erw [map_mul,mul_ne_zero_iff] at pass
  have ez:finrank ℂ (LinearMap.ker R0ᵀ.mulVecLin)=p:=by
    have v:=paper_enlarged_dimension_from_raw_empty_at_any_point rb u F N _ R0 w inj rad lift rW same
    rw [read u F layer pass.2] at v
    exact v.trans fix.symm
  have sub:=paper_original_support_in_Z_p60 R0 _ _ same
  refine ⟨u,F,N,k,pass.1,layer,orig,rW,inj,rad,f,hf,lift,n,R0,same,sub,hf.2.2.1,ez,?_⟩
  exact quotientGap sub (le_trans (le_of_eq hf.2.2.1) pc) (ez.symm ▸ big)

def gap24 (b c:ℕ) : Prop :=
  let r:=expected 8 b c
  let t:=3*b-deficit 8 b c
  ∃ μ p₀ w p, expanded23 b c r μ p₀ w p ∧ actual24 b c r μ p₀ w p ∧
    p₀≤c ∧ c+14+t<p ∧ 5*b+73+6*t<3*p ∧ 4*b+72+5*t<6*w ∧
    w<L 8 b ∧ w≤p ∧ p≤deficit 8 b c ∧
    (1+r*w-c*p)+(p-w)*(L 8 b-w)≤w*(deficit 8 b c-p) ∧
    (1+r*w-c*p)+5*(L 8 b-w)*(p-w)≤p*(deficit 8 b c-p)

theorem gapOnU2 (st : Strict 8 b c) (hp : P 8 b c) (hi : deficit 8 b c≤3*b)
    (hb : 90≤b) (bad : ¬ GridSpan 8 b c (expected 8 b c)) : gap24 b c := by
  obtain ⟨mu,p0,w,p,exp,pc,big,rest⟩:=separationOnU2 st hp hi hb bad
  have high:=(eight st hp hi hb).1
  have form:L 8 b=b+6:=by unfold L;omega
  obtain ⟨vol,pay,_⟩:=Reduction980.volume (c:=c) st.first st.ordered₁ (by omega)
  have cr:c≤expected 8 b c:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L 8 b by omega)
    exact (Nat.mul_le_mul_left c (show L 8 b≤deficit 8 b c by omega)).trans pay
  exact ⟨mu,p0,w,p,exp,actualGap (by omega) (by omega) cr (by omega) bad exp pc big,pc,big,rest⟩

def central24 (a b c : ℕ) := central21 a b c ∧ (a=8 → 90≤b → gap24 b c)

theorem shrinkCentral :
    secondPort1113 (onBand base central21) ↔ secondPort1113 (onBand base central24) := by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g cap edge
  by_cases grid:GridSpan a b c (expected a b c)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact grid
  apply h st ⟨⟨g.1.1,g.1.2,?_⟩,g.2⟩ cap edge
  rintro rfl hb
  exact gapOnU2 st (project g.1.1) cap hb grid

theorem target24 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base central24) ∧ secondPort1113 (onBand base finite22) :=
  target22.trans (and_congr shrinkCentral Iff.rfl)

#print axioms quotientGap
#print axioms actualGap
#print axioms gapOnU2
#print axioms shrinkCentral
#check target24
#print axioms target24
end
end RectangularH3.U2Jan
