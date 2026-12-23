import X2CommonMixedCollisionFullLedgerAtlas1225
import X2MixedCollisionShiftFamilyOfAtlas1225

namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1 RectangularH3.Contact RectangularH3.EarlyTransport46
open scoped BigOperators

theorem x2_common_mixed_collision_full_shift1442
    {a b c R k : ℕ} [NeZero a] {L : Type} [Fintype L]
    (ha : 7≤a) (hk : 2≤k) (hka : k+3≤a)
    (hc : 2*k+2=a ∨ 2*k+1=a ∨ 2*k=a)
    (G : Equiv.Perm (Fin a)) (hG : ∀u,G u=u+Fin.ofNat a k)
    (y δ σ : Fin a→ℕ) (receivers : L→Fin a) :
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
    let g:=receivers
    let i:=fun l=>G.symm (g l)
    let j:=fun l=>prev (i l)
    let p:=fun l=>prev (g l)
    let roster:=fun l=>(Finset.univ : Finset (rawBasic0134 (B:=B))).filter
      (fun s=>s.1≠g l ∧ s.1≠p l ∧ s.1≠i l)
    let free:=fun l=>(Finset.univ : Finset (Σu,Q u⊕T u)).filter
      (fun s=>s.1≠g l ∧ s.1≠p l ∧ s.1≠j l ∧ (s.1≠i l ∨ s.2.isLeft))
    (∀l,pc (i l)+eps (i l)+q (j l)+eps (j l)≤ell (g l)) →
    (∀l,((pc (i l)+eps (i l))*(d (i l)+1)-rem (i l))+
      (q (j l)*(d (j l)+1)+eps (j l)*(r (j l)+1))+δ (g l)=K (g l)*ell (g l)) →
    (∀l,0<rem (j l)→(a-4)*K (g l)+pc (j l)≤δ (g l)) →
    (∀l,0<rem (j l)→pc (j l)+(K (g l)-min (K (g l)) (pc (j l)-(d (j l)-r (j l))))*ell (g l)≤δ (g l)) →
    (∀l,rem (j l)=0→(a-3)*K (g l)≤δ (g l)) →
    (∀l,δ (g l)=R-M (g l)-M (p l)-pc (i l)-eps (i l)-q (j l)-eps (j l)-σ (g l)) →
    ∃ (e : ∀u,F u≃W u⊕(WP u⊕OC u)⊕EC u)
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
        ∃ t : Raw→ℂ,∀l,Good t l := by
  classical
  intro M next prev out d o q rem eps r pc ell K B Q T F W WP WC OC EC CN V₁ V₂ V₃ CR Raw O NN OO NB OB MB
    hD hK hOut hBasic hMass hC g i j p roster free hShort h78 hX1a hX1b hOrd h75
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,ho,hno⟩ :=
    x2_physical_collision_layout1059 ha hk hka G hG (0:Fin a)
  have hAtlas := x2_common_mixed_collision_full_ledger_atlas1225 (b:=b) (c:=c) (R:=R) ha G y δ σ
    hn ho hno hD hK hOut hBasic hMass hC
  exact x2_mixed_collision_shift_family_of_atlas1225 (b:=b) (c:=c) (R:=R) ha hk hka hc G hG y δ σ receivers
    hAtlas hShort h78 hX1a hX1b hOrd h75

#print axioms x2_common_mixed_collision_full_shift1442
end RectangularH3.X2
