import MultiRaw
import MultiLocal
import MultiVirtual

namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 55000
set_option Elab.async false

/-- The all-plane V24 §6.161 physical GridSpan, from the one original
reused local witness. Every face is specialized on the same global
raw coordinates. Original prior quotient G is polynomially extended
at its own rotated witness. The same chart also supplies the adjacent
face's leading prior physical lift. -/
theorem global_multi {s q m B k c R:ℕ}
    (hs:3≤s) (hq:q+2≤s) (hm:m+k=2*B)
    (d:HalfDivPhysicalLocalData2039 m ((s-q-2)*m) B k c R q) :
    GridSpan (2*s) B c (s*m) := by
  classical
  let a:=2*s
  let r:=s*m
  let N:=(s-q-2)*m
  let P:=q*m
  let σ:=HalfDivRawMulti s m B c
  let AIdx:=ArmIndex a B c r
  let RIdx:=TensorIndex a B c
  let α:(Fin s×Fin 2)≃Fin a:=finProdFinEquiv.trans (finCongr (Nat.mul_comm s 2))
  let J (g:Fin s):Fin m↪Fin r:=halfDivMarkMulti g
  let J0 (g:Fin s):Fin m↪Fin r:=halfDivTaggedMarkMulti hs hq g halfDivOwnTagMulti
  let J1 (g:Fin s):Fin m↪Fin r:=halfDivTaggedMarkMulti hs hq g halfDivSourceTagMulti
  let Jp (g:Fin s) (j:Fin q):Fin m↪Fin r:=halfDivTaggedMarkMulti hs hq g (halfDivPriorTagMulti j)
  let JE (g:Fin s):Fin N→Fin r:=halfDivExtraMarkMulti hs hq g
  let JP (g:Fin s):Fin P→Fin r:=halfDivPriorMarkMulti hs hq g
  have hJ0 (g:Fin s):J0 g=J g := by
    unfold J0 J halfDivTaggedMarkMulti;rw [halfDiv_own_planeMulti]
  let raw0:=halfDivRawWitnessMulti hs hq d
  let T:(σ→ℂ)→Fin r→ℂ:=halfDivRawTMulti
  let Y:(σ→ℂ)→Fin r→Fin B→ℂ:=halfDivRawYMulti
  let Z:(σ→ℂ)→Fin r→Fin c→ℂ:=halfDivRawZMulti
  let Tp:Fin r→MvPolynomial σ ℂ:=halfDivRawTMulti X
  let Yp:Fin r→Fin B→MvPolynomial σ ℂ:=halfDivRawYMulti X
  let Zp:Fin r→Fin c→MvPolynomial σ ℂ:=halfDivRawZMulti X
  have tEval (p:σ→ℂ) (i:Fin r):eval p (Tp i)=T p i := by simp [Tp,T,halfDivRawTMulti]
  have yEval (p:σ→ℂ) (i:Fin r) (b:Fin B):eval p (Yp i b)=Y p i b := by simp [Yp,Y,halfDivRawYMulti]
  have zEval (p:σ→ℂ) (i:Fin r) (f:Fin c):eval p (Zp i f)=Z p i f := by simp [Zp,Z,halfDivRawZMulti]
  have hRead (g:Fin s):
      (T (raw0 g)∘J0 g=d.ownT) ∧ (Y (raw0 g)∘J0 g=d.yo) ∧ (Z (raw0 g)∘J0 g=d.zo) ∧
      (T (raw0 g)∘J1 g=d.ts) ∧ (Y (raw0 g)∘J1 g=d.ys) ∧ (Z (raw0 g)∘J1 g=d.zs) ∧
      (Y (raw0 g)∘JE g=d.ye) ∧ (Z (raw0 g)∘JE g=d.ze) ∧ (Z (raw0 g)∘JP g=d.zp) ∧
      (∀ j,T (raw0 g)∘Jp g j=d.tp j) ∧ (∀ j,Y (raw0 g)∘Jp g j=d.yp j) :=
    halfDiv_raw_witness_readMulti hs hq d g
  let PP (g:Fin s) (j:Fin q):Matrix (Fin 2×Fin B) (Fin m) (MvPolynomial σ ℂ):=
    pairMatrix1302 (Tp∘Jp g j) (Yp∘Jp g j)
  have hPairMap (p:σ→ℂ) (g:Fin s) (j:Fin q):(PP g j).map (eval p)=
      pairMatrix1302 (T p∘Jp g j) (Y p∘Jp g j) := by
    ext ⟨h,b⟩ i
    simp [PP,pairMatrix1302,Matrix.map_apply,Function.comp_apply,map_mul,apply_ite,tEval,yEval]
    split <;> intro contra <;> contradiction
  have hPairAt0 (g:Fin s) (j:Fin q):(PP g j).map (eval (raw0 g))=pairMatrix1302 (d.tp j) (d.yp j) := by
    rw [hPairMap,(hRead g).2.2.2.2.2.2.2.2.2.1 j,(hRead g).2.2.2.2.2.2.2.2.2.2 j]
  have hQuotient (g:Fin s) (j:Fin q):∃ Q:Matrix (Fin k) (Fin 2×Fin B) (MvPolynomial σ ℂ),
      Q.map (eval (raw0 g))=d.G j ∧ Q*PP g j=0 ∧
      Generic (fun p:σ→ℂ=>Function.Injective ((PP g j).map (eval p)).mulVec ∧
        Function.Surjective (Q.map (eval p)).mulVec ∧
        LinearMap.range ((PP g j).map (eval p)).mulVecLin=LinearMap.ker (Q.map (eval p)).mulVecLin) := by
    have hFrame:=d.priorFrame j
    have hz:d.G j*pairMatrix1302 (d.tp j) (d.yp j)=0 := by
      ext b i
      let M:=pairMatrix1302 (d.tp j) (d.yp j)
      have hv:M.mulVec (Pi.single i (1:ℂ))∈LinearMap.ker (d.G j).mulVecLin := by
        rw [←hFrame.2.2.2.2]
        exact ⟨Pi.single i 1,rfl⟩
      change (d.G j).mulVec (M.mulVec (Pi.single i 1))=0 at hv
      rw [Matrix.mulVec_mulVec] at hv
      have h:=congrFun hv b
      simpa [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,M] using h
    apply polynomial_quotient_at_witness2039 (PP g j) (raw0 g) (d.G j)
      (by rw [hPairAt0];exact hFrame.2.2.2.1) hFrame.2.2.1 (by rw [hPairAt0];exact hz)
    simpa only [Fintype.card_fin,Fintype.card_prod] using hm
  choose Gpoly hGpoly using hQuotient
  let G (p:σ→ℂ) (g:Fin s) (j:Fin q):Matrix (Fin k) (Fin 2×Fin B) ℂ:=(Gpoly g j).map (eval p)
  have hGAt (g:Fin s):G (raw0 g) g=d.G := funext fun j=>(hGpoly g j).1
  let QPS (g:Fin s) (i:Fin m):Matrix (PriorRows1550 B q k) (PriorCols1550 m q) (MvPolynomial σ ℂ):=
    priorTest1550 (Tp∘J1 g) (Matrix.of (fun b j=>Yp (J1 g j) b)) (Gpoly g) i
  have hPSmap (p:σ→ℂ) (g:Fin s) (i:Fin m):(QPS g i).map (eval p)=
      priorTest1550 (T p∘J1 g) (Matrix.of (fun b j=>Y p (J1 g j) b)) (G p g) i := by
    unfold QPS;rw [priorTest_map1550]
    congr 1
    · funext j;exact tEval p _
    · ext b j;exact yEval p _ _
  have hPSat (g:Fin s) (i:Fin m):(QPS g i).map (eval (raw0 g))=
      priorTest1550 d.ts (Matrix.of (fun b j=>d.ys j b)) d.G i := by
    rw [hPSmap,(hRead g).2.2.2.1,hGAt]
    congr 1
    ext b j
    exact congrFun (congrFun (hRead g).2.2.2.2.1 j) b
  have hInv (g:Fin s) (i:Fin m):∃ C0:Matrix (PriorCols1550 m q) (PriorRows1550 B q k) ℂ,
      ((QPS g i).map (eval (raw0 g)))*C0=1 := by
    rw [hPSat]
    exact Matrix.mulVec_surjective_iff_exists_right_inverse.mp (d.priorRank i)
  choose C0 hC0 using hInv
  let Wpoly (g:Fin s) (j:Fin R) (i:Fin m):PriorCols1550 m q→MvPolynomial σ ℂ:=
    jointCorrect1550 (QPS g i) ((C0 g i).map C) (fun v=>C (d.w j i v))
  let W (p:σ→ℂ) (g:Fin s) (j:Fin R) (i:Fin m):PriorCols1550 m q→ℂ:=fun v=>eval p (Wpoly g j i v)
  have hWform (p:σ→ℂ) (g:Fin s) (j:Fin R) (i:Fin m):W p g j i=
      jointCorrect1550 ((QPS g i).map (eval p)) (C0 g i) (d.w j i) := by
    change (fun v=>eval p (jointCorrect1550 (QPS g i) ((C0 g i).map C) (fun v=>C (d.w j i v)) v))=_
    rw [jointCorrect_map1550]
    congr 1
    · ext a b;simp [Matrix.map_apply]
    · funext v;simp [Function.comp_apply]
  have hWAt (g:Fin s):W (raw0 g) g=d.w := by
    funext j i
    rw [hWform,jointCorrect_fixed1550 _ _ _ (hC0 g i)]
    rw [hPSat]
    exact d.priorZero j i
  have hWKer (p:σ→ℂ) (g:Fin s) (j:Fin R) (i:Fin m):
      (priorTest1550 (T p∘J1 g) (Matrix.of (fun b j=>Y p (J1 g j) b)) (G p g) i).mulVec (W p g j i)=0 := by
    rw [hWform,←hPSmap]
    exact jointCorrect_kernel1550 _ _ _
  let LA (g:Fin s):Matrix (TensorIndex 2 B c) (HalfDivLocalCols2039 m N P R B c) (MvPolynomial σ ℂ):=
    halfDivLocalMatrix2039 (Tp∘J0 g) (Yp∘J0 g) (Zp∘J0 g) (Tp∘J1 g) (Yp∘J1 g) (Zp∘J1 g)
      (Yp∘JE g) (Zp∘JE g) (Zp∘JP g) (fun j i l=>Wpoly g j i (.inl l)) d.u
  have hLAmap (p:σ→ℂ) (g:Fin s):(LA g).map (eval p)=
      halfDivLocalMatrix2039 (T p∘J0 g) (Y p∘J0 g) (Z p∘J0 g) (T p∘J1 g) (Y p∘J1 g) (Z p∘J1 g)
        (Y p∘JE g) (Z p∘JE g) (Z p∘JP g) (fun j i l=>W p g j i (.inl l)) d.u := by
    unfold LA;rw [halfDivLocalMatrix_map2039]
    congr 1 <;> funext <;> simp only [Function.comp_apply,tEval,yEval,zEval]
  have hLocal (g:Fin s):∃ p:σ→ℂ,Function.Surjective ((LA g).map (eval p)).mulVec := by
    refine ⟨raw0 g,?_⟩
    rw [hLAmap,hWAt]
    obtain ⟨ht0,hy0,hz0,ht1,hy1,hz1,hye,hze,hzp,_,_⟩:=hRead g
    rw [ht0,hy0,hz0,ht1,hy1,hz1,hye,hze,hzp]
    exact d.localRank
  have hSlope (g:Fin s):Generic (fun p:σ→ℂ=>Function.Injective (T p∘J g)) := by
    let e:Fin m↪σ:=⟨fun i=>.inl (J g i),by intro i j h;exact (J g).injective (Sum.inl.inj h)⟩
    exact halfDiv_generic_coordinates_injective2039 e
  have hYgen (g:Fin s):Generic (fun p:σ→ℂ=>Function.Surjective (Matrix.of (fun b i=>Y p (J g i) b)).mulVec) := by
    let MY:Matrix (Fin B) (Fin m) (MvPolynomial σ ℂ):=Matrix.of (fun b i=>Yp (J g i) b)
    have hMap (p:σ→ℂ):MY.map (eval p)=Matrix.of (fun b i=>Y p (J g i) b) := by ext b i;exact yEval p _ _
    have h0:Function.Surjective (MY.map (eval (raw0 g))).mulVec := by
      rw [hMap,←hJ0 g]
      have hYe:(Matrix.of (fun b i=>Y (raw0 g) (J0 g i) b):Matrix (Fin B) (Fin m) ℂ)=Matrix.of (fun b i=>d.yo i b) := by
        ext b i;exact congrFun (congrFun (hRead g).2.1 i) b
      rw [hYe];exact d.ownY
    exact (Contact.generic_surjective MY ⟨raw0 g,h0⟩).mono (fun p h=>by rwa [hMap] at h)
  have hPriorGen (g:Fin s) (i:Fin m):Generic (fun p:σ→ℂ=>
      Function.Surjective (priorTest1550 (T p∘J1 g) (Matrix.of (fun b j=>Y p (J1 g j) b)) (G p g) i).mulVec) := by
    exact (Contact.generic_surjective (QPS g i) ⟨raw0 g,by rw [hPSat];exact d.priorRank i⟩).mono
      (fun p h=>by rwa [hPSmap] at h)
  have hGgen (g:Fin s) (j:Fin q):Generic (fun p:σ→ℂ=>
      Function.Surjective (G p g j).mulVec ∧
      LinearMap.range (pairMatrix1302 (T p∘Jp g j) (Y p∘Jp g j)).mulVecLin=LinearMap.ker (G p g j).mulVecLin) := by
    exact (hGpoly g j).2.2.mono (fun p h=>⟨h.2.1,by rw [←hPairMap];exact h.2.2⟩)
  let plane (j:Fin r):Fin s:=(finProdFinEquiv.symm j:Fin s×Fin m).1
  have proj (g:Fin s) (j:Fin m) : plane (J g j)=g :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (g,j))
  let e:=halfDivAxis2039 α
  let x (p:σ→ℂ) (j:Fin r) (i:Fin a):ℂ:=e (plane j) 0 i+T p j*e (plane j) 1 i
  let p0 (p:σ→ℂ) (j:Fin r) (i:Fin a):ℂ:=T p j^2*(∑ l:Fin q,e (toEarlier hq (plane j) l) 0 i)
  let p1 (p:σ→ℂ) (j:Fin r) (i:Fin a):ℂ:=T p j^d.u*e (halfDivPartTargetMulti hs hq (plane j)) 0 i
  have hX (p:σ→ℂ) (g:Fin s) (j:Fin m) (i:Fin a):x p (J g j) i=e g 0 i+T p (J g j)*e g 1 i := by
    unfold x;rw [proj]
  let src (d:Fin s) := halfDivPlaneEquivMulti hs hq d halfDivSourceTagMulti
  let dest (d:Fin s) (l:Fin q) := halfDivPlaneEquivMulti hs hq d (halfDivPriorTagMulti l)
  have hp0 (p:σ→ℂ) (d:Fin s) (j:Fin m) (i:Fin a):
      p0 p (J1 d j) i=T p (J1 d j)^2*(∑ l:Fin q,e (dest d l) 0 i) := by
    have eq:plane (J1 d j)=src d := proj _ _
    unfold p0
    rw [eq]
    congr 1
    exact Finset.sum_congr rfl (fun l _ => by unfold src dest;rw [multi_prior_eq])
  have hp1 (p:σ→ℂ) (g:Fin s) (j:Fin m) (i:Fin a):
      p1 p (J1 g j) i=T p (J1 g j)^d.u*e g 0 i := by
    change T p (J1 g j)^d.u*e (halfDivPartTargetMulti hs hq (plane (J1 g j))) 0 i=_
    have hp:plane (J1 g j)=halfDivPlaneEquivMulti hs hq g halfDivSourceTagMulti := by
      exact proj _ _
    rw [hp,halfDiv_source_targetMulti]
  let HK:=Fin P×Fin k
  apply common_face_epsilon_grid2039 (H:=HK) (K:=Fin R×Fin m)
    (halfDivFaceRows2039 α) x p0 p1 Y Z LA hLocal
  intro g
  apply ((generic_forall hSlope).and ((generic_forall hYgen).and
    ((generic_forall (fun h=>generic_forall (hGgen h))).and
      (generic_forall (fun h=>generic_forall (hPriorGen h)))))).mono
  intro raw h
  obtain ⟨ht,hy,hG,hPR⟩:=h
  let M:=tangentMatrix (x raw) (Y raw) (Z raw)
  let N0:=tangentMatrix (fun j i=>x raw j i+p0 raw j i) (Y raw) (Z raw)-M
  let N1:=tangentMatrix (fun j i=>x raw j i+p1 raw j i) (Y raw) (Z raw)-M
  let sg:=halfDivPlaneEquivMulti hs hq g halfDivSourceTagMulti
  have hsJ:J1 g=J sg:=rfl
  have hOwn:∀ i a,x raw (J0 g i) a=e g 0 a+T raw (J0 g i)*e g 1 a := by
    rw [hJ0];exact hX raw g
  have hSrc:∀ i a,x raw (J1 g i) a=e sg 0 a+T raw (J1 g i)*e sg 1 a := by
    rw [hsJ];exact hX raw sg
  have hwY (j:Fin R) (i:Fin m) (b:Fin B):∑ l,W raw g j i (.inl l)*Y raw (J1 g l) b=0 := by
    have hh:=hWKer raw g j i
    rw [priorTest_read1550] at hh
    simpa only [Sum.elim_inl,Matrix.mulVec,dotProduct,Matrix.of_apply,Function.comp_apply,mul_comm,Pi.zero_apply]
      using congrFun hh (.inl b)
  let WPhys:Matrix AIdx (Fin R×Fin m) ℂ:=fun a p=>
    evenDivisorDependency1225 (T raw) (Function.extend (J1 g) (W raw g p.1 p.2∘Sum.inl) (fun _=>0)) (e sg 1) (Y raw) (Z raw) (J1 g p.2) a
  have hc : ∃ (V:Matrix AIdx HK ℂ) (Cw:Matrix AIdx (Fin R×Fin m) ℂ),
      M*V=0 ∧ N0*WPhys=M*Cw ∧
      ∀ (i:Fin P) (h:Fin 2) (b:Fin B),∃ (u0:AIdx→ℂ) (u1:HK→ℂ),
        M.mulVec u0+(N0*V).mulVec u1=fun (a,j,f)=>e g h a*(Pi.single b (1:ℂ):Fin B→ℂ) j*Z raw (JP g i) f := by
    have hJG (d:Fin s) (l:Fin q) :
        LinearMap.range (pairMatrix1302 (T raw∘Jp d l) (fun i=>Y raw (Jp d l i))).mulVecLin=
        LinearMap.ker (G raw d l).mulVecLin := (hG d l).2
    obtain ⟨Cw,hCw⟩:=correct_multi_matrix (J1 g) (Jp g) (T raw)
      (ht sg) (fun l=>ht (dest g l)) (e sg 0) (e sg 1) (fun l=>e (dest g l))
      (x raw) (p0 raw) (Y raw) (Z raw)
      hSrc (fun l=>hX raw (dest g l)) (hp0 raw g) (fun l=>hy (dest g l))
      (G raw g) (fun l=>(hG g l).1) (hJG g) (W raw g) (hWKer raw g)
    have hPrev (i:Fin P):∃ V:Matrix AIdx (Fin k) ℂ,M*V=0 ∧
        ∀ (h:Fin 2) (v:Fin B→ℂ),∃ (u0:AIdx→ℂ) (u1:Fin k→ℂ),
          M.mulVec u0+(N0*V).mulVec u1=fun (a,b,f)=>e g h a*v b*Z raw (JP g i) f := by
      let p:Fin q×Fin m:=finProdFinEquiv.symm i
      let d:=nextFace hq g p.1
      have vs : J1 d=Jp g p.1 := by
        change J (halfDivPlaneEquivMulti hs hq (nextFace hq g p.1) halfDivSourceTagMulti)=
          J (halfDivPlaneEquivMulti hs hq g (halfDivPriorTagMulti p.1))
        rw [multi_source_eq]
      have vr : dest d p.1.rev=g := multi_return_eq hs hq g p.1
      have h := virtual_multi (J1 d) (Jp d) (T raw) (ht (src d)) (fun l=>ht (dest d l))
        (e (src d) 0) (e (src d) 1) (fun l=>e (dest d l)) (x raw) (p0 raw) (Y raw) (Z raw)
        (hX raw (src d)) (fun l=>hX raw (dest d l)) (hp0 raw d) (fun l=>hy (dest d l))
        (G raw d) (fun l=>(hG d l).1) (hJG d) p.2 p.1.rev (hPR d p.2)
      dsimp only at h
      rw [vr,vs] at h
      exact h
    choose Vmark hVM using hPrev
    let V:Matrix AIdx HK ℂ:=fun a p=>Vmark p.1 a p.2
    have hV:M*V=0 := by
      ext a ⟨i,j⟩
      change (M*Vmark i) a j=0
      exact congrArg (fun M:Matrix RIdx (Fin k) ℂ=>M a j) (hVM i).1
    refine ⟨V,Cw,hV,hCw,?_⟩
    intro i h b
    obtain ⟨u0,u,hU⟩:=(hVM i).2 h (Pi.single b (1:ℂ))
    let u1:HK→ℂ:=fun j=>if j.1=i then u j.2 else 0
    refine ⟨u0,u1,?_⟩
    have hDiff:(N0*V).mulVec u1=(N0*Vmark i).mulVec u := by
      funext row
      change (∑ j:Fin P×Fin k,(N0*Vmark j.1) row j.2*u1 j)=_
      rw [Fintype.sum_prod_type]
      calc
        _=∑ j:Fin P,if j=i then ∑ t:Fin k,(N0*Vmark j) row t*u t else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj:j=i <;> simp [u1,hj]
        _=_ := by simp [Matrix.mulVec,dotProduct]
    rw [hDiff,hU]
  obtain ⟨V,Cw,hV,hC,hVirtual⟩:=hc
  rw [hLAmap]
  exact halfDiv_concrete_face_certificate2039 α g (J0 g) (J1 g) (JE g) (JP g)
    (T raw) (x raw) (p0 raw) (p1 raw) (Y raw) (Z raw) (e sg 0) (e sg 1) d.u
    (by rw [hsJ];exact ht sg) hOwn hSrc (hp1 raw g) (fun j i l=>W raw g j i (.inl l)) hwY
    V Cw hV hC hVirtual

/-- Direct true arithmetic half-divisor geometry. The exact CP2032
parameters plug here after changing the even-axis order if necessary.
There is no unproved source/physical/certificate parameter in this type. -/
theorem underfill_multi {s q R m B K l c:ℕ}
    (hs:3≤s) (hq:q+2≤s) (hR:R<K) (hb:K+2<B) (hl:0<l)
    (hB:B=K+2+R+q*K) (hm:m=K+2+2*(R+q*K)) (hc:m+q*m+l=c)
    (hUnder:(R+2)*m<(K+2)*l)
    (hN:l+(K+1)/2≤m+(s-q-2)*m)
    (hBudget:(K+2)*l≤(R+2)*m+2*((s-q-2)*m)) :
    GridSpan (2*s) B c (s*m) := by
  have hmCard:m+(K+2)=2*B := by omega
  obtain ⟨d⟩:=halfDiv_quotient_multi hR hb hl hB hm hUnder hN hBudget
  obtain ⟨d'⟩:=halfDiv_physical_local_data2039 hb hmCard hc d
  exact global_multi hs hq hmCard d'

#print axioms global_multi
#print axioms underfill_multi
end
end RectangularH3.EvenDivisor
