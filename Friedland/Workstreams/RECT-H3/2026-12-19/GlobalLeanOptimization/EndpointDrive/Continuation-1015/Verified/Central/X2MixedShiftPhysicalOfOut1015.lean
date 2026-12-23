import X2MixedFixedFullGeneric0615
import X2OriginalChartLabels0534
import X2PhysicalShiftLayout0615
import X2PaperAmbientReceiver0225
import X2CotypeIntersectionNumerator1352
import X2CotypeOriginalThirdSeed1702
import X2CotypeNeighborQuot1702
import X2MixedSource77AugRead0450
import X2ShortMenuCompensators0711
import X2MixedSource77Dims0450

namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1 RectangularH3.Contact RectangularH3.EarlyTransport46
open scoped BigOperators

private theorem native_basic_diagonal_image_all_marks0812 {B E I C : Type*}
    [Fintype B] [Fintype E]
    (A : LiteralDonor0134 ℂ B E I C) (v : B→ℂ) (a : ℂ) :
    nativeFullY0203 A (markedPhysicalDiagonal1352 A.slope a (nativeBasicLift0203 v)) =
      ∑ l:B,(v l*(A.slope (.inl l)-a)⁻¹) • A.y (.inl l) := by
  classical
  funext k
  change (∑ l:B⊕E,A.y l k*(markedPhysicalDiagonal1352 A.slope a (nativeBasicLift0203 v)) l)=_
  rw [Fintype.sum_sum_type]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hz : (∑ l:E,A.y (.inr l) k*(markedPhysicalDiagonal1352 A.slope a
      (nativeBasicLift0203 v)) (.inr l))=0 := by
    apply Finset.sum_eq_zero
    intro l _
    change A.y (.inr l) k*(1*0)=0
    rw [mul_zero,mul_zero]
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro l _
  change A.y (.inl l) k*((A.slope (.inl l)-a)⁻¹*v l) =
    v l*(A.slope (.inl l)-a)⁻¹*A.y (.inl l) k
  ring

/-- Actual cyclic labels, not supplied six embeddings, for the common
covered finite receiver family. The three modular collision equalities
are the exact exclusions needed by this noncolliding physical branch.
The receiver g may be pointed or unpointed. Donor i and j remain marked. All room and Hall budget conditions remain those of the original
integer ledger. -/
theorem x2_mixed_shift_physical_of_out1015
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
        ∃ t : Raw→ℂ,(∀l,Good t l) ∧ OutGood t) →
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
        ∃ t : Raw→ℂ,(∀l,Good t l) ∧ Physical t := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro M next prev out d o q rem eps r pc ell K B Q T F W WP WC OC EC CN V₁ V₂ V₃ CR Raw O NN OO NB OB MB
    g i j p roster free hInput
  have ha₀ : 0<a := by omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,ho,hno⟩ :=
    x2_physical_shift_layout0615 ha hk hka hc0 hc1 hc2 G hG (0:Fin a)
  obtain ⟨e,star,eZ,marks,hNone,hMarked,hStarless,SY,s,hS,se,hSE,hAll,_⟩ := hInput
  refine ⟨e,star,eZ,marks,hNone,hMarked,hStarless,SY,s,hS,se,hSE,?_⟩
  intro Good Physical
  have hGG : Generic (fun t : Raw→ℂ=>(∀l,Good t l) ∧ Physical t) :=
    hAll.mono (fun t h=>by
      let Rec := decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
      let Pout (u : Fin a) := cotypeNeighborQuot1702 (t ∘ Sum.inl) (out u)
      have hLoc : ∀l,Good t l := h.1
      obtain ⟨hY,hI,hPair,hDet,hRange,hNext,hOut',h77,hWC⟩ := h.2
      have hk (u : Fin a) : (cotypeNeighborQuot1702 (t ∘ Sum.inl) u).ker =
          (nativeFullY0203 (Rec.donor u)).range := by
        have hd : finrank ℂ (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range=M u := by
          rw [LinearMap.finrank_range_of_inj (hI u),Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
        rw [(cotype_neighbor_quot1702 _ u hd).1,hRange u]
      have hrY (u : Fin a) : span ℂ (Set.range (Rec.donor u).y)=
          (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range := by
        calc
          _=(nativeFullY0203 (Rec.donor u)).range := by
            rw [nativeFullY0203,Matrix.range_mulVecLin]
            congr 1
          _=_ := hRange u
      have hSpan (u : Fin a) : span ℂ (Set.range (Sum.elim (Rec.donor u).y (Rec.donor (prev u)).y))=⊤ := by
        have hUnion : Set.range (Sum.elim (Rec.donor u).y (Rec.donor (prev u)).y)=
            Set.range (Rec.donor u).y ∪ Set.range (Rec.donor (prev u)).y := by
          ext z
          constructor
          · rintro ⟨(l|l),rfl⟩
            · exact Or.inl ⟨l,rfl⟩
            · exact Or.inr ⟨l,rfl⟩
          · rintro (⟨l,rfl⟩|⟨l,rfl⟩)
            · exact ⟨.inl l,rfl⟩
            · exact ⟨.inr l,rfl⟩
        rw [hUnion,Submodule.span_union,hrY u,hrY (prev u)]
        exact hPair u (prev u) (fun h=>hn (prev u) (h.symm.trans (next.apply_symm_apply u).symm))
      have hCoeff := x2_mixed_native_coeff_mem0711 star e NB OB MB t
      refine ⟨hLoc,fun u=>hk (next u),hSpan,hCoeff.1,hCoeff.2,hNext,hRange,?_⟩
      intro l u hou mark w hp j₀
      have heps : eps u=1 := by
        have hh := mark.isLt
        change mark.val<eps u at hh
        by_cases hz : rem u=0
        · simp [eps,hz] at hh
        · simp [eps,hz]
      have hrem : 0<rem u := by
        by_contra hz
        have hr : rem u=0 := by omega
        simp [eps,hr] at heps
      obtain ⟨mark',hm⟩ := hMarked u hrem
      have hEq : mark'=mark := by
        apply Fin.ext
        have h₁ := mark'.isLt
        have h₂ := mark.isLt
        change mark'.val<eps u at h₁
        change mark.val<eps u at h₂
        omega
      rw [hEq] at hm
      let v := fun (l : CotypeOwnerSlot1444 (B u) (Q u⊕T u) (Fin c) (W u)
          (WP u) (OC u) (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u)) => t (.inr ⟨u,l⟩)
      have hSlope (b : B u) :
          v (.slope (.inl b))≠(star u).elim (v .anchor) (fun q=>v (.slope (.inr q))) := by
        rw [hm]
        intro h
        have he : (Rec.donor u).slope (.inl b)=(Rec.donor u).slope (.inr (.inr mark)) := h
        exact Sum.inl_ne_inr (hp.slopeDistinct u he)
      obtain ⟨_,_,_,_,hPO,_⟩ := x2_mixed_source_77_dims0450 v (star u) (e u) (hDet u) hSlope
      let L := cotypeBasicLift1444 (T:=Q u⊕T u) (fun b a=>v (.w b a))
      let Wp : Matrix (W u) (WP u) ℂ := fun a d=>v (.wp a d)
      let D := markedPhysicalDiagonal1352 (Rec.donor u).slope ((Rec.donor u).slope (.inr (.inr mark)))
      have hCol : (L*Wp).col w = nativeBasicLift0203 (E:=Q u⊕T u) (Rec.wp u w) := by
        funext l
        rw [Matrix.col_apply,Matrix.mul_apply]
        cases l with
        | inl b =>
          change (∑ a : W u, v (.w b a)*v (.wp a w))=Rec.wp u w b
          rfl
        | inr l =>
          change (∑ a : W u, (0:ℂ)*v (.wp a w))=0
          simp
      have hM : markedPhysicalDiagonal1352 (fun l=>v (.slope l))
          ((star u).elim (v .anchor) (fun q=>v (.slope (.inr q)))) ((L*Wp).col w)∈
          span ℂ (Set.range fun j : WP u⊕OC u =>
            (x2MixedOwnerSource0338 v (star u) (e u)).col ((e u).symm (.inr (.inl j)))) :=
        hPO ⟨_,subset_span ⟨w,rfl⟩,rfl⟩
      have hk' : ((Pout u).comp (nativeFullY0203 (Rec.donor u))).ker =
          span ℂ (Set.range fun j : WP u⊕OC u =>
            (x2MixedOwnerSource0338 v (star u) (e u)).col ((e u).symm (.inr (.inl j)))) := hOut' u
      rw [←hk'] at hM
      change Pout u (nativeFullY0203 (Rec.donor u)
        (markedPhysicalDiagonal1352 (Rec.donor u).slope
          ((star u).elim (Rec.anchor u) (fun q=>(Rec.donor u).slope (.inr q))) ((L*Wp).col w)))=0 at hM
      rw [hCol,hm] at hM
      change Pout u (nativeFullY0203 (Rec.donor u) (D (nativeBasicLift0203 (Rec.wp u w))))=0 at hM
      let C : Fin b→ℂ := ∑ h : B u, (Rec.wp u w h*
        ((Rec.donor u).slope (.inl h)-(Rec.donor u).slope (.inr (.inr mark)))⁻¹) •
        (Rec.donor u).y (.inl h)
      have hy : nativeFullY0203 (Rec.donor u) (D (nativeBasicLift0203 (Rec.wp u w))) = C :=
        native_basic_diagonal_image_all_marks0812 (Rec.donor u) (Rec.wp u w) ((Rec.donor u).slope (.inr (.inr mark)))
      have hZ : Pout u C=0 := by rw [←hy]; exact hM
      let P := actualNormalizedQuot0203 (SY l) (nativeYMarked0203 Rec (g l)) hp.yTop
      have hFull : nativeYMarked0203 Rec (g l)=nativeFullY0203 (Rec.donor (g l)) := by
        apply LinearMap.ext
        intro v
        funext k
        simp only [nativeYMarked0203,nativeFullY0203,Fintype.linearCombination_apply,
          Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVecLin_apply,Matrix.mulVec,
          dotProduct,Matrix.of_apply,mul_comm]
      have hPk : P.ker=(Pout u).ker := by
        change (actualNormalizedQuot0203 (SY l) (nativeYMarked0203 Rec (g l)) hp.yTop).ker=_
        rw [actual_normalized_quot_ker0203,hFull]
        change _ = (cotypeNeighborQuot1702 (t ∘ Sum.inl) (out u)).ker
        rw [hk (out u),hou]
      have hc : C∈P.ker := by rw [hPk]; exact hZ
      have hc' : P C=0 := hc
      simpa only [C,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hc' j₀)
  exact ⟨hGG,hGG.nonempty⟩
#print axioms x2_mixed_shift_physical_of_out1015
end RectangularH3.X2
