import QRActualUniformMxIntersectionsV2_2039

/- SOURCE ONLY: persistent joint actual raw guard for ALL subset maximum
   ranks and original terminal mass. The conclusions apply to EVERY
   later actual raw-layer u,F passing this guard, and every genuine
   compatible N,M,R0. Thus an actual lambda family can impose this same
   nonzero polynomial; one may not use an independently chosen F point.
   No lambda reach, geometry bank or whole record asserted here. -/
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) :=
  instFintypeMarkPairArm_sharp699 a b r
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

theorem qrActualJointGuardForUniformTerminal2039
    {a b c r τ mu w p:ℕ}
    (hab:r≤a*b) (ht:0<τ) (ta:τ≤a) (tb:τ≤b)
    (mass:a*b-r≤τ*(a+b-2-τ+1)) (rL:τ+2≤a+b)
    (mx:Fin (r+1)→ℕ) (fix:p=a*b-r+r*w+r-mx 0)
    (cap:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,
      ((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (ub:∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
      ∀(j:Fin (r+1))(s:Fin j.val↪Fin r),
        ((paperRawSubsetPolyP60 a b r j.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx j)
    (att:∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀(j:Fin (r+1))(s:Fin j.val↪Fin r),
        ((paperRawSubsetPolyP60 a b r j.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx j) :
    ∃q:MvPolynomial (PaperRawPairVars1716 a b r (Fin (r-c))⊕PaperRawFVars1716 a b r) ℂ,
      paperKernelHit1550 (paperRawKernelPoly1716 a b r (Fin (r-c))) mu q ∧
      ∀(u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ)
        (F:PaperRawFVars1716 a b r→ℂ),
        paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
        eval (Sum.elim u F) q≠0→
        ∀(N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ)
          (M:Matrix (Fin (a*b-r)) (Fin r) ℂ) (n:ℕ)
          (R0:Matrix (Fin (a*b-r)) (Fin n) ℂ),
          Function.Injective N.mulVec →
          range N.mulVecLin=ker (highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).mulVecLin →
          N*M=paperLiteralSupport1550 F →
          (∀i,paperRawOwnerRank1716 u F i=w) →
          let T (i:Fin r):=Nᵀ*paperRawArms2135 u i
          (∀i,(Mᵀ*T i).rank=w) →
          range R0.mulVecLin=paperPhysicalS2135 T M →
          let Z:=ker R0ᵀ.mulVecLin
          let C (i:Fin r):=(ker (T i)ᵀ.mulVecLin).comap Z.subtype
          finrank ℂ ↥Z=p ∧
          (∀i,finrank ℂ ↥(C i)=p-w) ∧
          (∀m≤r,∀s s':Fin m↪Fin r,
            finrank ℂ ↥(⊤ ⊓ ⨅ j,C (s j))=finrank ℂ ↥(⊤ ⊓ ⨅ j,C (s' j))) ∧
          (∀s:Fin τ↪Fin r,(⊤ ⊓ ⨅ j,C (s j))=⊥) := by
  classical
  let A:=paperRawKernelPoly1716 a b r (Fin (r-c))
  obtain ⟨qm,hitm,readm⟩:=qrActualAllMxGuard2039 mx ub att
  obtain ⟨qt,nqt,TP⟩:=paper_native_terminal_of_true_ceil_mass ht ta tb hab mass rL
  let raw:=rename (Sum.inl:PaperPairOnly2135 a b r→PaperRawPairVars1716 a b r (Fin (r-c))) qt
  have raw_ne:raw≠0:=fun h=>nqt ((rename_eq_zero_iff_of_injective qt Sum.inl_injective).mp h)
  obtain ⟨u0,_,layer0,_⟩:=att
  obtain ⟨s0,ns,hmax⟩:=high_rank_guard_at_seed2135 A u0
  have rank0:(A.map (eval u0)).rank=mu:=layer0.1
  have hitt:paperKernelHit1550 A mu (rename Sum.inl raw):=
    high_raw_test_hit2135 A mu s0 (fun h=>ns (h ▸ map_zero _))
      (fun v hv=>le_antisymm (cap v) (rank0 ▸ hmax v hv)) raw raw_ne
  refine ⟨qm*(rename Sum.inl raw),paper_actual_kernel_test_product1550 A mu cap _ _ hitm hitt,?_⟩
  intro u F layer pass N M n R0 inj rad lift rwOwner T mw hR Z C
  erw [map_mul,mul_ne_zero_iff] at pass
  have attHere:=readm u F layer pass.1
  have terminalTest:eval (u ∘ Sum.inl) qt≠0:=by
    have z:=pass.2
    erw [eval_rename] at z
    change eval u raw≠0 at z
    unfold raw at z
    erw [eval_rename] at z
    exact z
  let empty:Fin 0↪Fin r:=⟨Fin.elim0,fun v=>Fin.elim0 v⟩
  have ez:finrank ℂ ↥Z=p:=by
    have z:=paper_enlarged_dimension_from_raw_empty_at_any_point hab u F N M R0 w inj rad lift rwOwner hR
    rw [attHere 0 empty] at z
    exact z.trans fix.symm
  have dims (i:Fin r):finrank ℂ ↥(C i)=p-w:=by
    have e:=paper_actual_enlarged_owner_dim_p60 R0 T M hR i
    change (Mᵀ*T i).rank+finrank ℂ ↥(C i)=finrank ℂ ↥Z at e
    rw [mw i,ez] at e
    omega
  have uniform:=qrActualUniformIntersectionsFromMx2039 hab u F N M R0 inj rad lift rwOwner hR mx attHere
  have hpair (i:Fin r):(T i)ᵀ=(rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N:=by
    simp only [T,paperRawArms2135,Matrix.transpose_mul,Matrix.transpose_transpose]
  have terminal (s:Fin τ↪Fin r):(⊤ ⊓ ⨅ j,C (s j))=⊥:=by
    apply eq_bot_iff.mpr
    intro z hz
    have H:(N*ᵥz.val)=0:=by
      apply TP (u ∘ Sum.inl) terminalTest s
      intro i
      have mem:=(Submodule.mem_iInf _).mp hz.2 i
      change (T (s i))ᵀ.mulVecLin z.val=0 at mem
      rw [hpair,Matrix.mulVecLin_mul,LinearMap.comp_apply] at mem
      exact mem
    change z=0
    exact Subtype.ext (inj (by simpa using H))
  exact ⟨ez,dims,uniform,terminal⟩

#print axioms qrActualJointGuardForUniformTerminal2039
end
end RectangularH3.PaperPencil

