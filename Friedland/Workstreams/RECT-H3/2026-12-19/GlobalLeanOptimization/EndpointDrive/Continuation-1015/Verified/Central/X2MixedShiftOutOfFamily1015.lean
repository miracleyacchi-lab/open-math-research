import X2MixedFixedFullGeneric0615
import X2OriginalChartLabels0534
import X2PhysicalShiftLayout0615
import X2PaperAmbientReceiver0225
import X2CotypeIntersectionNumerator1352
import X2CotypeOriginalThirdSeed1702
import X2ActualAllOwnerOutGeneric0711
import X2MixedSource77RawOpen0450
import X2MixedMarkedComplementOpen0450

namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1 RectangularH3.Contact RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Actual cyclic labels, not supplied six embeddings, for the common
covered finite receiver family. The three modular collision equalities
are the exact exclusions needed by this noncolliding physical branch.
The receiver g may be pointed or unpointed. Donor i and j remain marked. All room and Hall budget conditions remain those of the original
integer ledger. -/
theorem x2_mixed_shift_out_of_family1015
    {a b c R k : ℕ} [NeZero a] {L : Type} [Fintype L]
    (ha : 7≤a) (hk : 2≤k) (hka : k+3≤a)
    (hc0 : 2*k+2≠a) (hc1 : 2*k+1≠a) (hc2 : 2*k≠a)
    (G : Equiv.Perm (Fin a)) (hG : ∀u,G u=u+Fin.ofNat a k)
    (y : Fin a→ℕ) (receivers : L→Fin a) :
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
    (∀u,2≤d u) → (∀u,d u<b-M (G u)) → (∀u,d u<b-M (out u)) →
    (∀u,b-M (G u)+3≤pc u) → (∀u,0<rem u→2*d u-rem u≤pc u) →
    let g:=receivers
    let i:=fun l=>G.symm (g l)
    let j:=fun l=>prev (i l)
    let p:=fun l=>prev (g l)
    let roster:=fun l=>(Finset.univ : Finset (rawBasic0134 (B:=B))).filter
      (fun s=>s.1≠g l ∧ s.1≠p l ∧ s.1≠i l)
    let free:=fun l=>(Finset.univ : Finset (Σu,Q u⊕T u)).filter
      (fun s=>s.1≠g l ∧ s.1≠p l ∧ s.1≠j l ∧ (s.1≠i l ∨ s.2.isLeft))
    (∃ (e : ∀u,F u≃W u⊕(WP u⊕OC u)⊕EC u)
      (star : ∀u,Option (Q u⊕T u))
      (eZ : ∀g,Fin c≃(F g⊕F (prev g))⊕Fin (ell g)),
    (∀u,star u=none → eps u=0) ∧
    (∀u,0<rem u→∃ t:T u,star u=some (.inr t)) ∧
    (∀u,rem u=0→star u=none) ∧
    let Rec:=fun t : Raw→ℂ=>decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
    let SZ:=fun l=>cotypeOriginalThirdSplit1702 (K:=ℂ) (g l) (p l) (eZ (g l))
    ∃ SY : ∀l,YTopSplit0203 ℂ B Q T (g l) (Fin b) (Fin (K (g l))),
      ∃ s : L→Finset (rawBasic0134 (B:=B)), (∀l,s l⊆roster l) ∧
      ∃ se : L→Finset (Σu,Q u⊕T u), (∀l,se l⊆free l) ∧
        let Good:=fun (t : Raw→ℂ) l=> ∃ hp : NativePivotGuard0203 (Rec t) (g l) (p l) (SY l) (SZ l),
          let R := normalizedPhysicalRow0203 (Rec t) (g l) (p l) (SY l) (SZ l) hp
          span ℂ (Set.range (nativeFixedBasicMat0534 R (i l) (j l) (s l)).col) ⊔
            span ℂ (Set.range (fun x : se l=>ordinary0134 (R.donor x.val.1) (.inr x.val.2)))=⊤
        Generic (fun t : Raw→ℂ=>∀l,Good t l) ∧
        ∃ t : Raw→ℂ,∀l,Good t l) →
    ∃ (e : ∀u,F u≃W u⊕(WP u⊕OC u)⊕EC u)
      (star : ∀u,Option (Q u⊕T u))
      (eZ : ∀g,Fin c≃(F g⊕F (prev g))⊕Fin (ell g))
      (_marks : Fin R≃(Σu,F u)),
    (∀u,star u=none → eps u=0) ∧
    (∀u,0<rem u→∃ t:T u,star u=some (.inr t)) ∧
    (∀u,rem u=0→star u=none) ∧
    let Rec:=fun t : Raw→ℂ=>decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
    let SZ:=fun l=>cotypeOriginalThirdSplit1702 (K:=ℂ) (g l) (p l) (eZ (g l))
    ∃ SY : ∀l,YTopSplit0203 ℂ B Q T (g l) (Fin b) (Fin (K (g l))),
      ∃ s : L→Finset (rawBasic0134 (B:=B)), (∀l,s l⊆roster l) ∧
      ∃ se : L→Finset (Σu,Q u⊕T u), (∀l,se l⊆free l) ∧
        let Good:=fun (t : Raw→ℂ) l=> ∃ hp : NativePivotGuard0203 (Rec t) (g l) (p l) (SY l) (SZ l),
          let R := normalizedPhysicalRow0203 (Rec t) (g l) (p l) (SY l) (SZ l) hp
          span ℂ (Set.range (nativeFixedBasicMat0534 R (i l) (j l) (s l)).col) ⊔
            span ℂ (Set.range (fun x : se l=>ordinary0134 (R.donor x.val.1) (.inr x.val.2)))=⊤
        let OutGood:=fun (t : Raw→ℂ) =>
          (∀u,Function.Injective (nativeFullY0203 ((Rec t).donor u))) ∧
          (∀u,Function.Injective (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVec) ∧
          (∀u v,u≠v→(cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range ⊔
            (cotypeOwnerEval1352 (t ∘ Sum.inl) v).mulVecLin.range=⊤) ∧
          (∀u,(x2MixedOwnerSource0338 (fun j=>t (.inr ⟨u,j⟩)) (star u) (e u)).det≠0) ∧
          (∀u,(nativeFullY0203 ((Rec t).donor u)).range = (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range) ∧
          NativeKernelCondition0203 (Rec t) (fun u=>cotypeNeighborQuot1702 (t ∘ Sum.inl) (next u)) ∧
          (∀u,((cotypeNeighborQuot1702 (t ∘ Sum.inl) (out u)).comp
            (nativeFullY0203 ((Rec t).donor u))).ker =
              span ℂ (Set.range fun j : WP u⊕OC u =>
                (x2MixedOwnerSource0338 (fun l=>t (.inr ⟨u,l⟩)) (star u) (e u)).col
                  ((e u).symm (.inr (.inl j))))) ∧
          (∀u, let v := fun (l : CotypeOwnerSlot1444 (B u) (Q u⊕T u) (Fin c)
              (W u) (WP u) (OC u) (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u)) => t (.inr ⟨u,l⟩)
            let c₀ := (star u).elim (v .anchor) (fun q=>v (.slope (.inr q)))
            Fintype.card (W u)+Fintype.card (WP u⊕OC u)≤
              (x2MixedSource77Aug0450 v (star u) (e u) (v .anchor)).rank ∧
            Fintype.card (W u)+Fintype.card (OC u)≤
              (x2MixedSource77Aug0450 v (star u) (e u) c₀).rank) ∧
          ∀u, Function.Bijective
            (Matrix.fromCols
              (fun a d=>t (.inr ⟨u,.wp a d⟩) : Matrix (W u) (WP u) ℂ)
              (fun a c=>t (.inr ⟨u,.wc a c⟩) : Matrix (W u) (WC u) ℂ)).mulVecLin
        Generic (fun t : Raw→ℂ=>(∀l,Good t l) ∧ OutGood t) ∧
        ∃ t : Raw→ℂ,(∀l,Good t l) ∧ OutGood t := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro M next prev out d o q rem eps r pc ell K B Q T F W WP WC OC EC CN V₁ V₂ V₃ CR Raw O NN OO NB OB MB
    hD hK hOut hBasic hMass g i j p roster free hInput
  have ha₀ : 0<a := by omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,ho,hno⟩ :=
    x2_physical_shift_layout0615 ha hk hka hc0 hc1 hc2 G hG (0:Fin a)
  obtain ⟨e,star,eZ,hNone,hMarked,hStarless,SY,s,hS,se,hSE,hGood,_⟩ := hInput
  have hDims := x2_original_native_dims0450 ha₀ G y hD hK hOut hBasic hMass
  have hSites (u : Fin a) : Fintype.card (F u)=M u := by
    have hs := (hDims.1 u).2.2.2.2
    change pc u+q u+eps u=M u at hs
    simpa only [F,Site0203,B,Q,T,Fintype.card_sum,Fintype.card_fin,Nat.add_assoc] using hs
  let marks : Fin R≃(Σu,F u) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sigma]
    simp_rw [hSites]
    exact (balanced_owner_total100 ha₀).symm)
  have hRem (u : Fin a) (hs : star u=none) : rem u=0 := by
    have he:=hNone u hs
    change (if rem u=0 then 0 else 1)=0 at he
    by_contra hn
    rw [if_neg hn] at he
    omega
  have hWCard (u : Fin a) : Fintype.card (W u)=d u := by
    simp only [W,Fintype.card_sum,Fintype.card_fin]
    exact Nat.sub_add_cancel (hDims.1 u).1
  have hOCard (u : Fin a) : Fintype.card (WP u⊕OC u)=o u := by
    simp only [WP,OC,Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_sub_of_le (hDims.1 u).2.1
  have hNone' (u : Fin a) (hs : star u=none) : IsEmpty (WP u) := by
    have he : r u=d u := by simp [r,hRem u hs]
    change IsEmpty (Fin (d u-r u))
    rw [he,Nat.sub_self]
    infer_instance
  have hDcap (u : Fin a) : Fintype.card (WP u)≤Fintype.card (W u) := by
    rw [hWCard]
    simp [WP]
  have hBcap (u : Fin a) : Fintype.card (W u)+Fintype.card (WP u)≤Fintype.card (B u) := by
    have hFloor := x2_paper_floor_marked_inputs2159 (y:=y u) ha₀ u (G u)
      ((x2_paper_floor_cotype2159 ha₀ G hD hOut).2.1 u (next u))
      ((x2_paper_floor_cotype2159 ha₀ G hD hOut).2.1 u (out u))
      (hD u) (hK u) (hOut u) (hBasic u) (hMass u)
    have hh := hFloor.2.2.2.2.2.1
    change 2*d u-r u≤pc u at hh
    rw [hWCard]
    simp only [WP,B,Fintype.card_fin]
    have hr : r u≤d u := (hDims.1 u).1
    omega
  have hAll:=x2_actual_all_owner_out_generic0711 (WC:=WC) (J₀:=Fin c) ha₀ G hn ho hno hD hOut
    star hNone' e hWCard hOCard (fun u=>(hSites u).symm) hDcap hBcap
  have h77 := x2_mixed_source_77_raw_open0450 (J₀:=Fin c) (Ω:=CR) (m:=M) (b:=b)
    (WC:=WC) next out star hNone' e hDcap hBcap
  have hWC := x2_mixed_marked_complement_open0450 (K:=ℂ) (J₀:=Fin c) (Ω:=CR)
    (B:=B) (Q:=Q) (T:=T) (OC:=OC) (EC:=EC) (V₁:=V₁) (V₂:=V₂) (V₃:=V₃)
    (fun u=>Fintype.card_sum : ∀u,Fintype.card (W u)=Fintype.card (WP u)+Fintype.card (WC u))
  refine ⟨e,star,eZ,marks,hNone,hMarked,hStarless,SY,s,hS,se,hSE,?_⟩
  intro Good OutGood
  have hGG : Generic (fun t : Raw→ℂ=>(∀l,Good t l) ∧ OutGood t) :=
    (hGood.and (hAll.and (h77.and hWC))).mono (fun t h=>by
      refine ⟨h.1,?_⟩
      obtain ⟨hY,hI,hP,hDet,hRange,hNext,hOut⟩ := h.2.1
      exact ⟨hY,hI,hP,hDet,hRange,hNext,hOut,h.2.2.1,h.2.2.2⟩)
  exact ⟨hGG,hGG.nonempty⟩
#print axioms x2_mixed_shift_out_of_family1015
end RectangularH3.X2
