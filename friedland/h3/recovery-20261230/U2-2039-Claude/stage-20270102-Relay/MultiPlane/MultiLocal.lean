import EvenDivisorGlobalLocalData2039
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 12000000
set_option Elab.async false
theorem halfDiv_quotient_multi {K R q m B N l:ℕ}
    (hR:R<K) (hb:K+2<B) (hl:0<l)
    (hB:B=K+2+R+q*K) (hm:m=K+2+2*(R+q*K))
    (hUnder:(R+2)*m<(K+2)*l) (hN:l+(K+1)/2≤m+N)
    (hBudget:(K+2)*l≤(R+2)*m+2*N) :
    Nonempty (HalfDivQuotientData2039 m N B (K+2) l R q) := by
  classical
  let k:=K+2
  let GCoord:=Fin q×PCoords1302 B k
  have hTarget:Generic (fun z:PCoords1302 B k→ℂ=>ActualPair1550 (rawP1302 z) ∧
      Function.Surjective (evenPencilBlock1442 (rawP1302 z) 1).mulVec) := by
    exact ((generic_actual_pair1550 hb).and (generic_all_slopes1442 (by omega) hb)).mono
      (fun z hz=>⟨hz.1,by simpa only [zero_smul,sub_zero] using hz.2.2 0⟩)
  have hPrior:Generic (fun p:GCoord→ℂ=>∀ g,ActualPair1550 (fun r hb=>p (g,r,hb)) ∧
      Function.Surjective (evenPencilBlock1442 (fun r hb=>p (g,r,hb)) 1).mulVec) := by
    apply generic_forall
    intro g
    let e:PCoords1302 B k↪GCoord:=⟨fun p=>(g,p),by intro a b h;exact congrArg Prod.snd h⟩
    exact generic_rename_pull1442 e hTarget
  by_cases hR0:R=0
  · subst R
    have hBudget0:k*l≤2*(m+N) := by unfold k;simp only [Nat.zero_add] at hBudget;omega
    have hT0:=zero_marked_actual_tail2039 (m:=m) (N:=N) (l:=l) (B:=B) (k:=k)
      (by omega) hb (by simpa only [show k-1=K+1 from by omega] using hN) hBudget0
    obtain ⟨z,hz,hPair,hSecond⟩:=(hT0.and hTarget).nonempty
    let σ:=NormalRaw1442 (m+N) l B⊕(Fin m⊕GCoord)
    let eT:Fin m↪σ:=⟨fun i=>.inr (.inl i),by intro i j h;exact Sum.inl.inj (Sum.inr.inj h)⟩
    let eG:GCoord↪σ:=⟨fun g=>.inr (.inr g),by intro i j h;exact Sum.inr.inj (Sum.inr.inj h)⟩
    let eP:NormalRaw1442 (m+N) l B↪σ:=⟨Sum.inl,Sum.inl_injective⟩
    let TY:(σ→ℂ)→Fin m→ℂ:=fun p i=>p (eT i)
    let Y:(σ→ℂ)→Matrix (Fin B) (Fin m) ℂ:=fun p b i=>normalRawY1442 (p∘eP) (Fin.castAdd N i) b
    let G:(σ→ℂ)→Fin q→Matrix (Fin k) (Fin 2×Fin B) ℂ:=fun p g r i=>p (eG (g,r,i))
    let A (i:Fin m):Matrix (PriorRows1550 B q k) (PriorCols1550 m q) (MvPolynomial σ ℂ):=
      priorTest1550 (fun j=>X (eT j)) (fun b j=>X (eP (.inr (Fin.castAdd N j,b))))
        (fun g r j=>X (eG (g,r,j))) i
    have hMap (p:σ→ℂ) (i:Fin m):(A i).map (eval p)=priorTest1550 (TY p) (Y p) (G p) i := by
      unfold A;erw [priorTest_map1550]
      congr 1
      · funext j;simp [TY,Function.comp_apply]
      · apply Matrix.ext;intro b j;exact eval_X _
      · funext g;apply Matrix.ext;intro r j;exact eval_X _
    have hBs:B=k+q*K := by simp only [Nat.add_zero] at hB;exact hB
    have hms:m=k+2*(q*K) := by simp only [Nat.zero_add] at hm;exact hm
    have hOld:∃ (t:Fin m→ℂ) (Y:Matrix (Fin B) (Fin m) ℂ)
        (G:Fin q→Matrix (Fin k) (Fin 2×Fin B) ℂ),Function.Injective t ∧
        Function.Surjective Y.mulVec ∧ ∀ i,Function.Surjective (priorTest1550 t Y G i).mulVec := by
      rw [hBs,hms]
      have aux:=prior_only_raw2039 (s:=K) (q:=q)
      dsimp only at aux
      exact aux
    obtain ⟨t0,Y0,G0,_,_,hP0⟩:=hOld
    let p0:σ→ℂ:=Sum.elim (Sum.elim (fun _=>0)
      (fun (i,b)=>Fin.addCases (fun j:Fin m=>Y0 b j) (fun _ : Fin N=>0) i))
      (Sum.elim t0 (fun (g,r,j)=>G0 g r j))
    have hP (i:Fin m):Generic (fun p:σ→ℂ=>Function.Surjective (priorTest1550 (TY p) (Y p) (G p) i).mulVec) := by
      have hw0:TY p0=t0 := rfl
      have hy0:Y p0=Y0 := by ext b j;simp [Y,p0,eP,normalRawY1442,Function.comp_apply]
      have hg0:G p0=G0 := rfl
      apply (Contact.generic_surjective (A i) ⟨p0,by rw [hMap,hw0,hy0,hg0];exact hP0 i⟩).mono
      intro p h;rw [hMap] at h;exact h
    obtain ⟨p,hpTail,hpG,hpT,hpPrior⟩:=((generic_rename_pull1442 eP hz).and
      ((generic_rename_pull1442 eG hPrior).and
        ((halfDiv_generic_coordinates_injective2039 eT).and (generic_forall hP)))).nonempty
    let ζ:=normalRawZ1442 (p∘eP)
    let y:=normalRawY1442 (p∘eP)
    let w:Fin 0→Fin m→PriorCols1550 m q→ℂ:=fun j=>Fin.elim0 j
    refine ⟨{
      Q:=rawP1302 z,G:=G p,ts:=TY p,ys:=fun i=>y (Fin.castAdd N i),
      zs:=fun i=>ζ (Fin.castAdd N i),ye:=fun i=>y (Fin.natAdd m i),ze:=fun i=>ζ (Fin.natAdd m i),
      w:=w,u:=0,targetPair:=hPair,targetSecond:=hSecond,priorPair:=hpG,
      slopes:=hpT,priorRank:=hpPrior,priorZero:=fun j=>Fin.elim0 j,tail:=?_}⟩
    exact zero_marked_tail_split2039 (TY p) ζ y (rawP1302 z) w 0 hpTail
  · have hPos:0<R:=Nat.pos_of_ne_zero hR0
    have hOld:∃ u:ℕ, Generic (fun z:PCoords1302 B k→ℂ=>
        Generic (fun p:NormalRaw1442 m l B→ℂ=>
          Generic (fun t:Fin m→ℂ=> Generic (fun g:GCoord→ℂ=>
            let Y:Matrix (Fin B) (Fin m) ℂ:=fun b i=>normalRawY1442 p i b
            let ζ:=normalRawZ1442 p
            let G:=fun j:Fin q=>fun r hb=>g (j,r,hb)
            Function.Injective t ∧
            (∀ i,Function.Surjective (priorTest1550 t Y G i).mulVec) ∧
            ∃ w:Fin R→Fin m→PriorCols1550 m q→ℂ,
              (∀ j i,(priorTest1550 t Y G i).mulVec (w j i)=0) ∧
              Generic (fun a:NormalRaw1442 N l B→ℂ=>
                prefixSolution1442 (markedResidual1520 (jointTests1550 t ζ Y w u (rawP1302 z)))
                  (evenPencilBlock1442 (rawP1302 z) 0).mulVecLin (evenPencilBlock1442 (rawP1302 z) 1).mulVecLin
                  (normalRawZ1442 a) (normalRawY1442 a) N=⊥))))) := by
      unfold GCoord k
      rw [hB]
      exact joint_underfill_all_generic2039 hl (by omega) hPos (by omega) hm hUnder hN hBudget
    obtain ⟨u,hGen⟩:=hOld
    obtain ⟨z,hz,hPair,hSecond⟩:=(hGen.and hTarget).nonempty
    obtain ⟨p,hp⟩:=hz.nonempty
    obtain ⟨t,ht⟩:=hp.nonempty
    obtain ⟨g,hg,hGP⟩:=(ht.and hPrior).nonempty
    obtain ⟨hTS,hPR,w,hW,hTail⟩:=hg
    obtain ⟨a,hA⟩:=hTail.nonempty
    exact ⟨{
      Q:=rawP1302 z,G:=fun j r i=>g (j,r,i),ts:=t,ys:=normalRawY1442 p,zs:=normalRawZ1442 p,
      ye:=normalRawY1442 a,ze:=normalRawZ1442 a,w:=w,u:=u,targetPair:=hPair,targetSecond:=hSecond,
      priorPair:=hGP,slopes:=hTS,priorRank:=hPR,priorZero:=hW,tail:=hA}⟩


#print axioms halfDiv_quotient_multi
end
end RectangularH3.EvenDivisor
