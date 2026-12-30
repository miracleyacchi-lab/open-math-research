import QRLoss49FromOriginalMxV4_2039

/- SOURCE ONLY: actual physical f_i, owner-arm annihilator, enlarged
   same-peak S/Z, and original true H_j raw open. No arbitrary label or
   auxiliary nonzero support assumption. The accepted constant-loss
   49 rules out w=0 arithmetically, hence the real support M≠0. -/
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) :=
  instFintypeMarkPairArm_sharp699 a b r
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

/-- Actual f columns are in physical owner kernels. Their span is in
    the same enlarged Z, and the exact prior owner-dimension identity
    reads the dimension of this very intersection. -/
theorem qrActualOwnerPositiveAndCap2039
    {E I A R : Type} [Fintype E] [Fintype I] [Fintype A] [Fintype R]
    (i0 : I) (K : I→Submodule ℂ (E→ℂ)) (f : ∀i,K i)
    (T : I→Matrix E A ℂ) (R0 : Matrix E R ℂ)
    (hker : ∀i,K i=ker (T i)ᵀ.mulVecLin)
    (p w L0 : ℕ) (hw : 0<w)
    (hR : range R0.mulVecLin=paperPhysicalS2135 T (paperLabelMatrix2135 K f))
    (hZ : finrank ℂ (ker R0ᵀ.mulVecLin)=p)
    (weight : ∀i,((paperLabelMatrix2135 K f)ᵀ*T i).rank=w)
    (rankT : ∀i,L0≤(T i).rank) :
    w<p ∧ p-w≤Fintype.card E-L0 := by
  classical
  let M := paperLabelMatrix2135 K f
  let Z := ker R0ᵀ.mulVecLin
  have nonzero : M≠0 := by
    intro eq
    have h:=weight i0
    change (Mᵀ*T i0).rank=w at h
    rw [eq] at h
    simp at h
    omega
  have existsEntry : ∃ e i,M e i≠0 := by
    by_contra! all
    apply nonzero
    ext e i
    exact all e i
  obtain ⟨e,i,ne⟩:=existsEntry
  have column : (f i).val ∈ range M.mulVecLin := by
    refine ⟨fun j=>if j=i then 1 else 0,?_⟩
    funext q
    change (∑ j:I,M q j*(if j=i then 1 else 0))=(f i).val q
    rw [Finset.sum_eq_single i]
    · calc
        _ = M q i := by simp
        _ = (f i).val q := rfl
    · intro j _ hn
      simp [hn]
    · simp
  have zmem : (f i).val∈Z :=
    paper_original_support_in_Z_p60 R0 T M hR column
  let Q := ker (T i)ᵀ.mulVecLin
  let C := Q.comap Z.subtype
  have fk : (f i).val∈Q := by
    change (f i).val∈ker (T i)ᵀ.mulVecLin
    rw [←hker i]
    exact (f i).property
  let v : Z := ⟨(f i).val,zmem⟩
  have vm : v∈C := fk
  have vn : v≠0 := by
    intro eq
    apply ne
    change (f i).val e=0
    exact congrArg (fun z:Z=>z.val e) eq
  have cpos : 0<finrank ℂ ↥C := by
    by_contra! nonpos
    have bot : C=⊥ := Submodule.finrank_eq_zero.mp (by omega)
    rw [bot] at vm
    exact vn (by simpa using vm)
  have wplus:=paper_actual_enlarged_owner_dim_p60 R0 T M hR i
  change (Mᵀ*T i).rank+finrank ℂ ↥C=finrank ℂ ↥Z at wplus
  have weighti : (Mᵀ*T i).rank=w:=weight i
  have zrank : finrank ℂ ↥Z=p:=hZ
  rw [weighti,zrank] at wplus
  let inc : ↥C→ₗ[ℂ] ↥Q := {
    toFun := fun x=>⟨x.val.val,x.property⟩
    map_add' := by intro x y;apply Subtype.ext;rfl
    map_smul' := by intro z x;apply Subtype.ext;rfl }
  have inj : Function.Injective inc := by
    intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z:↥Q=>z.val) eq
  have cap:=LinearMap.finrank_le_finrank_of_injective inj
  have rk:=LinearMap.finrank_range_add_finrank_ker (T i)ᵀ.mulVecLin
  rw [Module.finrank_pi] at rk
  change (T i).transpose.rank+finrank ℂ ↥Q=Fintype.card E at rk
  rw [Matrix.rank_transpose] at rk
  have lo:=rankT i
  omega

/-- Exact same-peak positivity and owner-kernel dimension bound at the
    unchanged raw profile. Need no assumption w>0, p>w or g≤E−L.
    The raw polynomial test used to obtain rankT is the original
    true all-selected H_j open at j=1 and M=0, not a new matrix. -/
theorem qrActualSamePeakPositiveGAndDim2039
    {a b c r τ mu p0 w p : ℕ}
    (hr:0<r)(ab:r≤a*b)(cr:c≤r)
    (ht:0<τ)(ta:τ≤a)(tb:τ≤b)
    (width:a+b-2≤a*b-r)(mass:a*b-r≤τ*(a+b-2-τ+1))
    (minimal:∀j,0<j→j<τ→j*(a+b-2-j+1)<a*b-r)
    (rL:τ+2≤a+b)(room:a*b-r+(τ+1)≤r)(bad:¬GridSpan a b c r)
    (mx:Fin (r+1)→ℕ)(pc:p0≤c)(wp:w≤p)(pe:p≤a*b-r)
    (fix:p=a*b-r+r*w+r-mx 0)
    (cap:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,
      ((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w)
    (ub:∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
      ∀(j:Fin (r+1))(s:Fin j.val↪Fin r),
        ((paperRawSubsetPolyP60 a b r j.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx j)
    (att:∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀(j:Fin (r+1))(s:Fin j.val↪Fin r),
        ((paperRawSubsetPolyP60 a b r j.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx j)
    (Er:a*b-r≤r)(budget:c*(a*b-r)≤r*(a+b-2)) :
    0<w ∧ w<p ∧ p-w≤(a*b-r)-(a+b-2) := by
  classical
  have s49:=qrLoss49FromOriginalMx2039 hr ab cr ht ta tb mass minimal rL room bad
    mx pc wp pe fix cap peak ub att Er budget
  have hw : 0<w := by
    by_contra! no
    have eq : w=0 := by omega
    have s:=s49.2
    change (1+r*w-c*p)+(p-w)*((a+b-2-(τ-2))-w)≤w*(a*b-r-p) at s
    rw [eq] at s
    simp only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero,Nat.zero_mul] at s
    have Lpos : 0<a+b-2-(τ-2) := by omega
    have pp : p=0 := by
      by_contra nz
      have pos:=Nat.mul_pos (Nat.pos_of_ne_zero nz) Lpos
      omega
    simp [pp] at s
  let empty:Fin 0↪Fin r:=⟨Fin.elim0,fun v=>Fin.elim0 v⟩
  obtain ⟨ua,Fa,la',ea⟩:=att
  obtain ⟨dq,dqH,read⟩:=paper_empty_subset_kernel_guard_for_enlarged_dimension (m:=mx 0)
    (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) (mu:=mu) (fun u F hy=>ub u F hy 0 empty)
    ⟨ua,Fa,la',ea 0 empty⟩
  obtain ⟨nu,p',w',cap',pk,_,allq⟩:=paper_actual_kernel_peak_negative_49_rows0031 (t:=τ) hr ab cr room bad
  obtain ⟨rfl,rfl,rfl⟩:=high_peaks_agree_across_genuine_layers2227 hr peak pk cap cap'
  obtain ⟨qh,nh,HP⟩:=paper_true_all_selected_Hj_open_p60 ab
  let qraw:=rename (Sum.inl : PaperPairOnly2135 a b r→PaperRawPairVars1716 a b r (Fin (r-c))) qh
  have raw_ne : qraw≠0:=fun h=>nh ((rename_eq_zero_iff_of_injective qh Sum.inl_injective).mp h)
  let A:=paperRawKernelPoly1716 a b r (Fin (r-c))
  obtain ⟨u0,_,layer,_,_⟩:=peak.witness
  obtain ⟨s0,ns,hmax⟩:=high_rank_guard_at_seed2135 A u0
  have rank0 : (A.map (eval u0)).rank=mu:=layer.1
  have rawHit : paperKernelHit1550 A mu (rename Sum.inl qraw):=
    high_raw_test_hit2135 A mu s0 (fun h=>ns (h ▸ map_zero _))
      (fun v hv=>le_antisymm (cap v) (rank0 ▸ hmax v hv)) qraw raw_ne
  have joint:=paper_actual_kernel_test_product1550 A mu cap dq (rename Sum.inl qraw) dqH rawHit
  obtain ⟨u,N,F,_,hnz,hLayer,_,hW,hN,hRad,f,hf,hF,_,R0,hR,_,_,_,_,_⟩:=allq _ joint
  erw [map_mul,mul_ne_zero_iff] at hnz
  have htest:eval (u ∘ Sum.inl) qh≠0:=by
    have z:=hnz.2
    erw [eval_rename] at z
    change eval u qraw≠0 at z
    unfold qraw at z
    erw [eval_rename] at z
    exact z
  let K (i : Fin r):=ker ((RectangularH3.SharedSpine.rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N).mulVecLin
  let T (i : Fin r):=Nᵀ*paperRawArms2135 u i
  let M := paperLabelMatrix2135 K f
  let Z := ker R0ᵀ.mulVecLin
  have ez:finrank ℂ Z=p:=by
    have v:=paper_enlarged_dimension_from_raw_empty_at_any_point ab u F N M R0 w hN hRad hF hW hR
    rw [read u F hLayer hnz.1] at v
    exact v.trans fix.symm
  have hker (i:Fin r):K i=ker (T i)ᵀ.mulVecLin:=by
    simp only [K,T,paperRawArms2135,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hweight:∀i,(Mᵀ*T i).rank=w:=hf.2.2.2
  let M0 : Matrix (Fin (a*b-r)) (Fin r) ℂ:=0
  have hw0:∀i:Fin r,(M0ᵀ*T i).rank=0:=by intro i;simp [M0]
  have HJ0:=HP (Fin (r-c)) u N htest hN M0 0 hw0
  have rankT (i:Fin r):a+b-2≤(T i).rank:=by
    let emb:Fin 1↪Fin r:=⟨fun _=>i,fun x y _=>Subsingleton.elim x y⟩
    have jp:0<min a (min b r):=by simp only [lt_min_iff];omega
    let P (j:Fin 1):=Submodule.map (T (emb j)).mulVecLin (M0ᵀ*T (emb j)).mulVecLin.ker
    have close:=HJ0 ⟨0,jp⟩ emb
    change min (a*b-r) (1*(a+b-1-1))≤1*0+
      finrank ℂ (⨆ j:Fin 1,P j :Submodule ℂ (Fin (a*b-r)→ℂ)) at close
    have left : min (a*b-r) (1*(a+b-1-1))=a+b-2:=by
      rw [show a+b-1-1=a+b-2 by omega,one_mul,min_eq_right width]
    rw [left,show 1*0=0 by decide,zero_add] at close
    have sub:(⨆ j:Fin 1,P j :Submodule ℂ (Fin (a*b-r)→ℂ))≤range (T i).mulVecLin:=by
      apply iSup_le
      intro j
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,rfl⟩
    have hi:=Submodule.finrank_mono sub
    change _≤(T i).rank at hi
    omega
  have bounds:=qrActualOwnerPositiveAndCap2039 (⟨0,hr⟩:Fin r) K f T R0 hker
    p w (a+b-2) hw hR ez hweight rankT
  exact ⟨hw,bounds.1,by simpa only [Fintype.card_fin] using bounds.2⟩

#print axioms qrActualOwnerPositiveAndCap2039
#print axioms qrActualSamePeakPositiveGAndDim2039
end
end RectangularH3.PaperPencil

