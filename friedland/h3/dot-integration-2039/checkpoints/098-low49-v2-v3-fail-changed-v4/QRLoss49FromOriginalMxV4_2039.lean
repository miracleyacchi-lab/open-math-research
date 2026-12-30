import QRLiveLoss49AtActualPeakV4_2039

/-! Source-only bank-free constant-loss (49) scalar wrapper.
    Literal Sharp699.lean lines 226–238 and 253–271; the later mark,
    physical offer, and strong(50) are deliberately NOT assumed here.
    Actual raw cap/peak, attained same mx profile, rank identity and
    original bad grid are unchanged; no weak B2→peak assertion. -/
-- Exact original selected local finite-index instance, not a recreated Fintype.
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) :=
  instFintypeMarkPairArm_sharp699 a b r
namespace RectangularH3.PaperPencil
open Matrix LinearMap Module MvPolynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

theorem qrLoss49FromOriginalMx2039
    {a b c r τ mu p0 w p:ℕ} (hr:0<r)(ab:r≤a*b)(cr:c≤r)
    (ht:0<τ)(ta:τ≤a)(tb:τ≤b)(mass:a*b-r≤τ*(a+b-2-τ+1))
    (minimal:∀j,0<j→j<τ→j*(a+b-2-j+1)<a*b-r)
    (rL:τ+2≤a+b)(room:a*b-r+(τ+1)≤r)(bad:¬GridSpan a b c r)
    (mx:Fin (r+1)→ℕ)(_pc:p0≤c)(_wp:w≤p)(pe:p≤a*b-r)(fix:p=a*b-r+r*w+r-mx 0)
    (cap:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w)
    (ub:∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx t)
    (att:∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx t)
    (Er:a*b-r≤r)(budget:c*(a*b-r)≤r*(a+b-2))
    : let E:=a*b-r;let L:=a+b-2;let D:=1+r*w-c*p
      w<L ∧ D+(p-w)*((L-(τ-2))-w)≤w*(E-p) := by
  classical
  intro E L D
  have all:= qrLiveLoss49AtActualPeak2039 hr ab cr ht ta tb mass minimal rL room bad cap peak
  let empty:Fin 0↪Fin r:=⟨Fin.elim0,fun v=>Fin.elim0 v⟩
  obtain ⟨ua,Fa,la',ea⟩:=att
  obtain ⟨dq,dqH,read⟩:=paper_empty_subset_kernel_guard_for_enlarged_dimension (m:=mx 0)
    (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) (mu:=mu) (fun u F hy=>ub u F hy 0 empty)
    ⟨ua,Fa,la',ea 0 empty⟩
  obtain ⟨u,N,F,_,nz,raw,_,oh,inj,rad,_,_,same,_,R0,trueS,_,s49⟩:=all dq dqH
  let Z:=ker R0ᵀ.mulVecLin
  have ez:finrank ℂ Z=p:=by
    have v:=paper_enlarged_dimension_from_raw_empty_at_any_point ab u F N _ R0 w inj rad same oh trueS
    rw [read u F raw nz] at v;exact v.trans fix.symm
  have es:finrank ℂ ((Fin E→ℂ)⧸Z)=E-p:=by
    have d:=Z.finrank_quotient_add_finrank
    rw [ez,Module.finrank_pi,Fintype.card_fin] at d;exact Nat.eq_sub_of_add_eq d
  change (1+r*w-c*finrank ℂ Z)+(finrank ℂ Z-w)*((L-(τ-2))-w)≤w*finrank ℂ ((Fin E→ℂ)⧸Z) at s49
  rw [ez,es] at s49
  dsimp only [E] at s49
  have wL:w<L:=paper_real_weight_strict_cap_p60 Er budget (Nat.add_sub_of_le pe) (by omega)
  exact ⟨wL,s49⟩

#print axioms qrLoss49FromOriginalMx2039
end
end RectangularH3.PaperPencil
