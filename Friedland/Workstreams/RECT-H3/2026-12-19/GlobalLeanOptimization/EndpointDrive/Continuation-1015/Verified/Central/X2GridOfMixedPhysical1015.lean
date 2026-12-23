import X2PaperAmbientReceiver0225
import X2CotypeMixedNativeOrigin2253
import X2CotypeIntersectionNumerator1352
import X2CotypeOriginalThirdSeed1702
import X2CotypeNeighborQuot1702
import X2ShortPhysicalExit0812

namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1 RectangularH3.Contact RectangularH3.EarlyTransport46
open scoped BigOperators

theorem x2_grid_of_mixed_physical1015
    {a b c R k : ℕ} [NeZero a] 
    (ha : 7≤a)
    (G : Equiv.Perm (Fin a)) (hG : ∀u,G u=u+Fin.ofNat a k)
    (y : Fin a→ℕ)  :
    let M:=balancedOwner100 a R
    let next:=finRotate a
    let prev:=next.symm
    let out:=G.trans next
    let d:=fun u=>M u+M (next u)-b
    let o:=fun u=>M u+M (out u)-b
    let q:=fun u=>y u/d u
    let rem:=fun u=>y u%d u
    let eps:=fun u=>if rem u=0 then 0 else 1
    let r:=fun u=>if rem u=0 then d u else rem u
    let pc:=fun u=>M u-q u-eps u
    let ell:=fun g=>c-b-d (prev g)
    let K:=fun g=>b-M g
    let B:=fun u=>Fin (pc u)
    let Q:=fun u=>Fin (q u)
    let T:=fun u=>Fin (eps u)
    let F:=Site0203 B Q T
    let W:=fun u=>Fin (d u-r u)⊕Fin (r u)
    let WP:=fun u=>Fin (d u-r u)
    let WC:=fun u=>Fin (r u)
    let OC:=fun u=>Fin (o u-(d u-r u))
    let EC:=fun u=>Fin (M u-(d u+o u))
    let CN:=fun (m n : ℕ)=>((Fin b ↪ (Fin m⊕Fin n)) × (Fin m⊕Fin n))
    let V₁:=fun u=>CN (M u) (M (next u))
    let V₂:=fun u=>CN (M u) (M (out u))
    let V₃:=fun u=>Fin (M u)
    let CR:=Σ u : Fin a,Fin b × Fin (M u)
    let Raw:=CR ⊕ (Σu,CotypeOwnerSlot1444 (B u) (Q u⊕T u) (Fin c)
      (W u) (WP u) (OC u) (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u))
    let O:=fun u=>x2LiteralOwnerMatrix0225 (K:=ℂ) (m:=M) (b:=b) u
    let NN:=fun u=>cotypeUniversalIntersection1352 (O u) (O (next u))
    let OO:=fun u=>cotypeUniversalIntersection1352 (O u) (O (out u))
    let NB:=fun x u=>(NN u).map (eval x)
    let OB:=fun x u=>(OO u).map (eval x)
    let MB:=fun x u=>(O u).map (eval x)
    let g : Fin a→Fin a := id
    let i:=fun l=>G.symm (g l)
    let j:=fun l=>prev (i l)
    let p:=fun l=>prev (g l)
    let roster:=fun l=>(Finset.univ : Finset (rawBasic0134 (B:=B))).filter
      (fun s=>s.1≠g l ∧ s.1≠p l ∧ s.1≠i l)
    let free:=fun l=>(Finset.univ : Finset (Σu,Q u⊕T u)).filter
      (fun s=>s.1≠g l ∧ s.1≠p l ∧ s.1≠j l ∧ (s.1≠i l ∨ s.2.isLeft))
    (∃ (e : ∀u,F u≃W u⊕(WP u⊕OC u)⊕EC u)
      (star : ∀u,Option (Q u⊕T u))
      (eZ : ∀g,Fin c≃(F g⊕F (prev g))⊕Fin (ell g))
      (_marks : Fin R≃(Σu,F u)),
    (∀u,star u=none → eps u=0) ∧
    (∀u,0<rem u→∃ t:T u,star u=some (.inr t)) ∧
    (∀u,rem u=0→star u=none) ∧
    let Rec:=fun t : Raw→ℂ=>decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
    let SZ:=fun l=>cotypeOriginalThirdSplit1702 (K:=ℂ) (g l) (p l) (eZ (g l))
    ∃ SY : ∀l,YTopSplit0203 ℂ B Q T (g l) (Fin b) (Fin (K (g l))),
      ∃ s : Fin a→Finset (rawBasic0134 (B:=B)), (∀l,s l⊆roster l) ∧
      ∃ se : Fin a→Finset (Σu,Q u⊕T u), (∀l,se l⊆free l) ∧
        let Good:=fun (t : Raw→ℂ) l=> ∃ hp : NativePivotGuard0203 (Rec t) (g l) (p l) (SY l) (SZ l),
          let R := normalizedPhysicalRow0203 (Rec t) (g l) (p l) (SY l) (SZ l) hp
          span ℂ (Set.range (nativeFixedBasicMat0534 R (i l) (j l) (s l)).col) ⊔
            span ℂ (Set.range (fun x : se l=>ordinary0134 (R.donor x.val.1) (.inr x.val.2)))=⊤
        let Physical:=fun (t : Raw→ℂ) =>
          (∀u,(cotypeNeighborQuot1702 (t ∘ Sum.inl) (next u)).ker=
            (nativeFullY0203 ((Rec t).donor (next u))).range) ∧
          (∀u,span ℂ (Set.range (Sum.elim ((Rec t).donor u).y ((Rec t).donor (prev u)).y))=⊤) ∧
          (∀u l,(Rec t).wp u l∈span ℂ (Set.range ((Rec t).w u))) ∧
          (∀u l,(Rec t).wc u l∈span ℂ (Set.range ((Rec t).w u))) ∧
          NativeKernelCondition0203 (Rec t) (fun u=>cotypeNeighborQuot1702 (t ∘ Sum.inl) (next u)) ∧
          (∀u, (nativeFullY0203 ((Rec t).donor u)).range=(cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range) ∧
          ∀ l u,out u=g l→∀ (mark:T u) (w:WP u)
            (hp:NativePivotGuard0203 (Rec t) (g l) (p l) (SY l) (SZ l))
            (j₀:Fin (K (g l))),
            (∑ h : B u,(Rec t).wp u w h*
              (((Rec t).donor u).slope (.inl h)-((Rec t).donor u).slope (.inr (.inr mark)))⁻¹*
              (actualNormalizedQuot0203 (SY l) (nativeYMarked0203 (Rec t) (g l)) hp.yTop
                (((Rec t).donor u).y (.inl h))) j₀)=0
        Generic (fun t : Raw→ℂ=>(∀l,Good t l) ∧ Physical t) ∧
        ∃ t : Raw→ℂ,(∀l,Good t l) ∧ Physical t) →
    GridSpan a b c R := by
  classical
  intro M next prev out d o q rem eps r pc ell K B Q T F W WP WC OC EC CN V₁ V₂ V₃ CR Raw O NN OO NB OB MB
    g i j p roster free hInput
  obtain ⟨e,star,eZ,marks,hNone,hMarked,hStarless,SY,s,hS,se,hSE,hGen,t,hGood,hPhys⟩ := hInput
  let Rec := decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
  let SZ := fun u => cotypeOriginalThirdSplit1702 (K:=ℂ) u (prev u) (eZ u)
  have hLoc (u : Fin a) : ∃ hp : NativePivotGuard0203 Rec u (prev u) (SY u) (SZ u),
      let A := normalizedPhysicalRow0203 Rec u (prev u) (SY u) (SZ u) hp
      span ℂ (Set.range (nativeFixedBasicMat0534 A (i u) (j u) (s u)).col) ⊔
      span ℂ (Set.range (fun l : se u=>ordinary0134 (A.donor l.val.1) (.inr l.val.2)))=⊤ := hGood u
  choose hp hFull using hLoc
  obtain ⟨hNext,hSpan,hWP,hWC,hNative,hRange,hKill⟩ := hPhys
  have hNrot (u : Fin a) : next u=u+1 := finRotate_apply u
  have hComm (u : Fin a) : G (next u)=next (G u) := by
    simp only [hNrot,hG]
    ac_rfl
  have hA (u : Fin a) : G (i u)=u := G.apply_symm_apply u
  have hB (u : Fin a) : out (j u)=u := by
    change next (G (j u))=u
    rw [←hComm]
    have hji : next (j u)=i u := next.apply_symm_apply _
    rw [hji,hA]
  exact short_grid_of_native_all_full0812 Rec marks (by omega : 0<a)
    next prev G out i j (fun u=>next.apply_symm_apply u) hA hB SY SZ hp hSpan s se
    (fun u=>cotypeNeighborQuot1702 (t ∘ Sum.inl) (next u)) hNext hNative hWP hWC
    (fun u mark w k=>hKill (out u) u rfl mark w (hp (out u)) k) hFull

#print axioms x2_grid_of_mixed_physical1015
end RectangularH3.X2
