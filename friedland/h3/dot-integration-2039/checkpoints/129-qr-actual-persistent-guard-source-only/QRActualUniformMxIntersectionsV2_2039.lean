import SelectedActualStrong49Core2039

/- SOURCE ONLY: one actual raw kernel nonvanishing guard at the attested
   common mx maximum; exact rank-to-intersection dimension using the
   original actual physical S, Z and T_i and the literal raw subset
   matrix. No new genericity assumption for subspaces. -/
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) :=
  instFintypeMarkPairArm_sharp699 a b r
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

/-- Persistent guard for all raw subset maxima, built at the one actual
    attested common u,F. Uses the old Dual694 finite product of genuine
    minor guards. At any later raw-layer/flag point where q is nonzero,
    every original subset matrix has its literal maximal rank mx. -/
theorem qrActualAllMxGuard2039 {a b r mu:ℕ} {O:Type}
    (mx:Fin (r+1)→ℕ)
    (ub:∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=O) mu u F→
      ∀(j:Fin (r+1))(s:Fin j.val↪Fin r),
        ((paperRawSubsetPolyP60 a b r j.val O s).map (eval (Sum.elim u F))).rank≤mx j)
    (att:∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=O) mu u F ∧
      ∀(j:Fin (r+1))(s:Fin j.val↪Fin r),
        ((paperRawSubsetPolyP60 a b r j.val O s).map (eval (Sum.elim u F))).rank=mx j) :
    ∃q:MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ,
      paperKernelHit1550 (paperRawKernelPoly1716 a b r O) mu q ∧
      ∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=O) mu u F→
        eval (Sum.elim u F) q≠0→
        ∀(j:Fin (r+1))(s:Fin j.val↪Fin r),
          ((paperRawSubsetPolyP60 a b r j.val O s).map (eval (Sum.elim u F))).rank=mx j := by
  classical
  obtain ⟨u0,F0,layer,ea⟩:=att
  let Idx:=Σ j:Fin (r+1),Fin j.val↪Fin r
  choose d dh lower using fun i:Idx=>high_rank_guard_at_seed2135
    (paperRawSubsetPolyP60 a b r i.1.val O i.2) (Sum.elim u0 F0)
  let q:=∏i:Idx,d i
  have non (u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ):
      eval (Sum.elim u F) q≠0 ↔ ∀i:Idx,eval (Sum.elim u F) (d i)≠0:=by
    simp [q,Finset.prod_ne_zero_iff]
  refine ⟨q,⟨u0,F0,layer.1,layer.2,(non u0 F0).mpr dh⟩,?_⟩
  intro u F l nz j s
  have lo:=lower (⟨j,s⟩:Idx) (Sum.elim u F) ((non u F).mp nz ⟨j,s⟩)
  change ((paperRawSubsetPolyP60 a b r j.val O s).map (eval (Sum.elim u0 F0))).rank≤
    ((paperRawSubsetPolyP60 a b r j.val O s).map (eval (Sum.elim u F))).rank at lo
  rw [ea j s] at lo
  exact le_antisymm (ub u F l j s) lo

/-- The actual original radial matrix has rank r when its kernel is
    literally the range of the actual injective (ab-r)-column N. -/
theorem qrActualRadialRankFromN2039 {a b r:ℕ} {O:Type}
    (hab:r≤a*b) (u:PaperRawPairVars1716 a b r O→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ)
    (inj:Function.Injective N.mulVec)
    (rad:range N.mulVecLin=ker (highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).mulVecLin):
    (highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).rank=r:=by
  have k0:ker N.mulVecLin=⊥:=LinearMap.ker_eq_bot.mpr inj
  have nr:=LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [k0,finrank_bot,add_zero,Module.finrank_pi,Fintype.card_fin] at nr
  have dim:=LinearMap.finrank_range_add_finrank_ker
    (highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).mulVecLin
  rw [←rad,nr,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at dim
  change (highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).rank+(a*b-r)=a*b at dim
  omega

/-- Actual raw subset rank is r w + r + dim(S + selected true arm
    spaces). The exact original annihilator dimension identities then
    establish equality of every actual same-size C_i intersection when
    the literal maximum mx is read on one fixed actual u,F,N,M,R0. -/
theorem qrActualUniformIntersectionsFromMx2039 {a b r q w:ℕ} {O:Type}
    (hab:r≤a*b) (u:PaperRawPairVars1716 a b r O→ℂ)
    (F:PaperRawFVars1716 a b r→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ)
    (M:Matrix (Fin (a*b-r)) (Fin r) ℂ)
    (R0:Matrix (Fin (a*b-r)) (Fin q) ℂ)
    (inj:Function.Injective N.mulVec)
    (rad:range N.mulVecLin=ker (highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).mulVecLin)
    (lift:N*M=paperLiteralSupport1550 F)
    (weight:∀i,paperRawOwnerRank1716 u F i=w)
    (hR:range R0.mulVecLin=paperPhysicalS2135 (fun i=>Nᵀ*paperRawArms2135 u i) M)
    (mx:Fin (r+1)→ℕ)
    (att:∀(j:Fin (r+1))(s:Fin j.val↪Fin r),
      ((paperRawSubsetPolyP60 a b r j.val O s).map (eval (Sum.elim u F))).rank=mx j) :
    let Z:=ker R0ᵀ.mulVecLin
    let C(i:Fin r):=Submodule.comap Z.subtype (Nᵀ*paperRawArms2135 u i).transpose.mulVecLin.ker
    ∀ n≤r,∀ x y:Fin n↪Fin r,
      finrank ℂ ↥(⊤ ⊓ ⨅ j,C (x j))=finrank ℂ ↥(⊤ ⊓ ⨅ j,C (y j)):=by
  classical
  intro Z C n hn x y
  let T(i:Fin r):=Nᵀ*paperRawArms2135 u i
  let Q(s:Fin n↪Fin r):Submodule ℂ (Fin (a*b-r)→ℂ):=
      range R0.mulVecLin ⊔ ⨆ j,range (T (s j)).mulVecLin
  let d(s:Fin n↪Fin r):ℕ:=finrank ℂ ↥(⊤ ⊓ ⨅ j,C (s j))
  have hrad:=qrActualRadialRankFromN2039 hab u N inj rad
  have read (s:Fin n↪Fin r):mx ⟨n,by omega⟩=r*w+r+finrank ℂ ↥(Q s):=by
    have hv:=paper_concrete_raw_subset_rank_p60 (s:=fun j:Fin n=>s j)
      u F N M rad hrad lift w weight
    change ((paperRawSubsetPolyP60 a b r n O s).map (eval (Sum.elim u F))).rank=
      r*w+r+finrank ℂ ↥(paperPhysicalS2135 T M ⊔ ⨆ j:Fin n,range (T (s j)).mulVecLin) at hv
    rw [att ⟨n,by omega⟩ s,←hR] at hv
    exact hv
  have comp (s:Fin n↪Fin r): finrank ℂ ↥(Q s)+d s=a*b-r:=by
    have he:=paper_physical_subset_rank_to_intersection_p60 R0 (fun j:Fin n=>T (s j))
    change finrank ℂ ↥(Q s)+
      finrank ℂ ↥(Z ⊓ ⨅ j:Fin n,ker (T (s j))ᵀ.mulVecLin)=
      Fintype.card (Fin (a*b-r)) at he
    have hc:=paper_actual_intersection_dimension_p60 Z
      (fun j:Fin n=>ker (T (s j))ᵀ.mulVecLin)
    change finrank ℂ ↥(⨅ j:Fin n,C (s j))=
      finrank ℂ ↥(Z ⊓ ⨅ j:Fin n,ker (T (s j))ᵀ.mulVecLin) at hc
    rw [Fintype.card_fin,←hc] at he
    simpa only [d,top_inf_eq] using he
  have rx:=read x
  have ry:=read y
  have cx:=comp x
  have cy:=comp y
  change d x=d y
  omega

#print axioms qrActualAllMxGuard2039
#print axioms qrActualRadialRankFromN2039
#print axioms qrActualUniformIntersectionsFromMx2039
end
end RectangularH3.PaperPencil

