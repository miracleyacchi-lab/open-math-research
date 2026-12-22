import X2CommonMarkedFullLedgerAtlas0711

namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1 RectangularH3.Contact RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Actual finite family of receivers covered by the marked-short
basic-sufficient geometry. The common e/star/third splits are fixed
first, then label selections and top coordinates. The finite product
of their actual rank polynomials yields ONE original raw point where
every receiver in this covered family spans. Uncovered receiver
branches are not asserted. -/
theorem x2_common_marked_full_family_point0711
    {a b c R : ℕ} {L : Type} [Fintype L] (ha : 0<a) (G : Equiv.Perm (Fin a)) (y δ σ : Fin a→ℕ) (idx : L→Fin 6↪Fin a)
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
    let i:=fun l=>idx l 1
    let j:=fun l=>idx l 0
    let g:=fun l=>idx l 3
    let p:=fun l=>prev (g l)
    let roster:=fun l=>(Finset.univ : Finset (rawBasic0134 (B:=B))).filter
      (fun s=>s.1≠g l ∧ s.1≠p l ∧ s.1≠i l)
    let free:=fun l=>(Finset.univ : Finset (Σu,Q u⊕T u)).filter
      (fun s=>s.1≠g l ∧ s.1≠p l ∧ s.1≠j l ∧ (s.1≠i l ∨ s.2.isLeft))
    (∀l,next (j l)=i l) → (∀l,out (j l)=g l) →
    (∀l,next (i l)=idx l 2) → (∀l,out (i l)=idx l 4) →
    (∀l,next (g l)=idx l 4) → (∀l,out (g l)=idx l 5) → (∀l,G (i l)=g l) →
    (∀l,g l≠p l) → (∀l,i l≠p l) → (∀l,j l≠p l) →
    (∀l,0<rem (i l)) → (∀l,0<rem (j l)) → (∀l,rem (g l)=0) →
    (∀l,pc (i l)+eps (i l)+q (j l)+eps (j l)≤ell (g l)) →
    (∀l,((pc (i l)+eps (i l))*(d (i l)+1)-r (i l))+
      (q (j l)*(d (j l)+1)+eps (j l)*(r (j l)+1))+δ (g l)=K (g l)*ell (g l)) →
    (∀l,(a-4)*K (g l)+pc (j l)≤δ (g l)) →
    (∀l,pc (j l)+(K (g l)-min (K (g l)) (pc (j l)-(d (j l)-r (j l))))*ell (g l)≤δ (g l)) →
    (∀l,δ (g l)=R-M (g l)-M (p l)-pc (i l)-eps (i l)-q (j l)-eps (j l)-σ (g l)) →
    ∃ (e : ∀u,F u≃W u⊕(WP u⊕OC u)⊕EC u)
      (star : ∀u,Option (Q u⊕T u))
      (eZ : ∀g,Fin c≃(F g⊕F (prev g))⊕Fin (ell g)),
    (∀u,star u=none→eps u=0) ∧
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
        ∃ t : Raw→ℂ,∀l,Good t l := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro M next prev out d o q rem eps r pc ell K B Q T F W WP WC OC EC CN V₁ V₂ V₃ CR Raw O NN OO NB OB MB
    hD hK hOut hBasic hMass hC i j g p roster free hjN hjO hiN hiO hgN hgO hGi hgp hip hjp hi hj hg
    hShort h78 hX1a hX1b h75
  obtain ⟨e,star,eZ,hNone,hMarked,hStarless,hEach⟩ :=
    x2_common_marked_full_ledger_atlas0711 (b:=b) (c:=c) (R:=R) ha G y δ σ hn ho hno hD hK hOut hBasic hMass hC
  refine ⟨e,star,eZ,hNone,hMarked,hStarless,?_⟩
  intro Rec SZ
  have hLocal (l : L) :
      ∃ SY : YTopSplit0203 ℂ B Q T (g l) (Fin b) (Fin (K (g l))),
        ∃ s:Finset (rawBasic0134 (B:=B)),s⊆roster l ∧
      ∃ se:Finset (Σu,Q u⊕T u),se⊆free l ∧
        Generic (fun t : Raw→ℂ=>∃ hp : NativePivotGuard0203 (Rec t) (g l) (p l) SY (SZ l),
          let R := normalizedPhysicalRow0203 (Rec t) (g l) (p l) SY (SZ l) hp
          span ℂ (Set.range (nativeFixedBasicMat0534 R (i l) (j l) s).col) ⊔
            span ℂ (Set.range (fun x:se=>ordinary0134 (R.donor x.val.1) (.inr x.val.2)))=⊤) :=
    hEach (idx l) (hjN l) (hjO l) (hiN l) (hiO l) (hgN l) (hgO l) (hGi l)
      (hgp l) (hip l) (hjp l) (hi l) (hj l) (hg l) (hShort l) (h78 l) (hX1a l) (hX1b l) (h75 l)
  choose SY s hS se hSE hG using hLocal
  have hCommon := generic_forall hG
  exact ⟨SY,s,hS,se,hSE,hCommon,hCommon.nonempty⟩

#print axioms x2_common_marked_full_family_point0711
end RectangularH3.X2
