import X2ActualMarkedShortFullOriginalGenericPointedG0711
import X2OriginalChartLabels0534
import X2ActualMarkedShortFullOriginalGeneric0615

namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1 RectangularH3.Contact RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Fix a single actual original chart and a single third-axis split per
receiver BEFORE selecting any local Hall witnesses. This theorem handles
all marked-i,j, unmarked-g, six-distinct, short full-roster
receivers in that one chart. Other receiver branches are not claimed.
The predecessor is the actual finRotate inverse, not idx 2. -/
theorem x2_common_marked_full_ledger_atlas_all_g_marks0711
    {a b c R : ℕ} (ha : 0<a) (G : Equiv.Perm (Fin a)) (y δ σ : Fin a→ℕ)
    (hn : ∀u,u≠finRotate a u) (ho : ∀u,u≠(G.trans (finRotate a)) u)
    (hno : ∀u,finRotate a u≠(G.trans (finRotate a)) u) :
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
    (∀g,M (prev g)+M g≤c) →
    ∃ (e : ∀u,F u≃W u⊕(WP u⊕OC u)⊕EC u)
      (star : ∀u,Option (Q u⊕T u))
      (eZ : ∀g,Fin c≃(F g⊕F (prev g))⊕Fin (ell g)),
    (∀u,star u=none→eps u=0) ∧
    (∀u,0<rem u→∃ t:T u,star u=some (.inr t)) ∧
    (∀u,rem u=0→star u=none) ∧
    let Rec:=fun t : Raw→ℂ=>decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
    ∀ (idx : Fin 6↪Fin a),
      let i:=idx 1
      let j:=idx 0
      let g:=idx 3
      let p:=prev g
      let roster:=(Finset.univ : Finset (rawBasic0134 (B:=B))).filter (fun l=>l.1≠g ∧ l.1≠p ∧ l.1≠i)
      let free:=(Finset.univ : Finset (Σu,Q u⊕T u)).filter
        (fun l=>l.1≠g ∧ l.1≠p ∧ l.1≠j ∧ (l.1≠i ∨ l.2.isLeft))
      next j=i → out j=g → next i=idx 2 → out i=idx 4 →
      next g=idx 4 → out g=idx 5 → G i=g →
      g≠p → i≠p → j≠p →
      0<rem i → 0<rem j →
      pc i+eps i+q j+eps j≤ell g →
      ((pc i+eps i)*(d i+1)-r i)+(q j*(d j+1)+eps j*(r j+1))+δ g=K g*ell g →
      (a-4)*K g+pc j≤δ g →
      pc j+(K g-min (K g) (pc j-(d j-r j)))*ell g≤δ g →
      δ g=R-M g-M p-pc i-eps i-q j-eps j-σ g →
      let SZ:=cotypeOriginalThirdSplit1702 (K:=ℂ) g p (eZ g)
      ∃ SY : YTopSplit0203 ℂ B Q T g (Fin b) (Fin (K g)),
        ∃ s:Finset (rawBasic0134 (B:=B)),s⊆roster ∧
        ∃ se:Finset (Σu,Q u⊕T u),se⊆free ∧
        Generic (fun t : Raw→ℂ => ∃ hp : NativePivotGuard0203 (Rec t) g p SY SZ,
          let R := normalizedPhysicalRow0203 (Rec t) g p SY SZ hp
          span ℂ (Set.range (nativeFixedBasicMat0534 R i j s).col) ⊔
            span ℂ (Set.range (fun l:se=>ordinary0134 (R.donor l.val.1) (.inr l.val.2)))=⊤) := by
  classical
  intro M next prev out d o q rem eps r pc ell K B Q T F W WP WC OC EC CN V₁ V₂ V₃ CR Raw O NN OO NB OB MB
    hD hK hOut hBasic hMass hC
  obtain ⟨e,star,_hSites,hT,hNone,hMarked,hStarless,hZ⟩ :=
    x2_original_chart_labels0534 ha G y hD hK hOut hBasic hMass
  let eZ (g : Fin a) : Fin c≃(F g⊕F (prev g))⊕Fin (ell g) :=
    Classical.choice (hZ g (prev g) c (next.apply_symm_apply g) (hC g))
  refine ⟨e,star,eZ,hNone,hMarked,hStarless,?_⟩
  intro Rec idx i j g p roster free hjN hjO hiN hiO hgN hgO hGi hgp hip hjp hi hj
    hShort h78 hX1a hX1b h75 SZ
  obtain ⟨si,hsi⟩ := hMarked i hi
  obtain ⟨sj,hsj⟩ := hMarked j hj
  let _ : Subsingleton (T j) := hT j
  by_cases hg : rem g=0
  · exact x2_actual_marked_short_full_original_generic0615
      (B:=B) (Q:=Q) (T:=T) (IZ:=Fin (K g)) (J₀:=Fin c) (J:=Fin (ell g))
      ha G idx hjN hjO hiN hiO hgN hgO hGi p (next.apply_symm_apply g) hgp hip hjp
      si sj star hsi hsj (hStarless g hg) hn ho hno y (δ g) (σ g)
      hD hK hOut hBasic hMass (fun u=>Fintype.card_fin _) (fun u=>Fintype.card_fin _)
      (fun u=>Fintype.card_fin _) hNone (Fintype.card_fin _)
      (by simpa only [Fintype.card_fin] using hShort)
      (by simpa only [Fintype.card_fin] using h78) hX1a
      (by simpa only [Fintype.card_fin] using hX1b) h75 e (eZ g)
  · obtain ⟨sg,hsg⟩ := hMarked g (Nat.pos_of_ne_zero hg)
    exact x2_actual_marked_short_full_original_generic_pointed_g0711
      (B:=B) (Q:=Q) (T:=T) (IZ:=Fin (K g)) (J₀:=Fin c) (J:=Fin (ell g))
      ha G idx hjN hjO hiN hiO hgN hgO hGi p (next.apply_symm_apply g) hgp hip hjp
      si sj (.inr sg) star hsi hsj hsg hn ho hno y (δ g) (σ g)
      hD hK hOut hBasic hMass (fun u=>Fintype.card_fin _) (fun u=>Fintype.card_fin _)
      (fun u=>Fintype.card_fin _) hNone (Fintype.card_fin _)
      (by simpa only [Fintype.card_fin] using hShort)
      (by simpa only [Fintype.card_fin] using h78) hX1a
      (by simpa only [Fintype.card_fin] using hX1b) h75 e (eZ g)
#print axioms x2_common_marked_full_ledger_atlas_all_g_marks0711
end RectangularH3.X2
