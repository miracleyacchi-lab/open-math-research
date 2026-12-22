import X2CommonMarkedShiftPhysicalAllGMarks0812
import X2ShortPhysicalExit0812

namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1 RectangularH3.Contact RectangularH3.EarlyTransport46
open scoped BigOperators

theorem x2_grid_of_all_marked_short0812
    {a b c R k : ℕ} [NeZero a] 
    (ha : 7≤a) (hk : 2≤k) (hka : k+3≤a)
    (hc0 : 2*k+2≠a) (hc1 : 2*k+1≠a) (hc2 : 2*k≠a)
    (G : Equiv.Perm (Fin a)) (hG : ∀u,G u=u+Fin.ofNat a k)
    (y δ σ : Fin a→ℕ)  :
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
    let _F:=Site0203 B Q T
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
    let _Raw:=CR ⊕ (Σu,CotypeOwnerSlot1444 (B u) (Q u⊕T u) (Fin c)
      (W u) (WP u) (OC u) (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u))
    let O:=fun u=>x2LiteralOwnerMatrix0225 (K:=ℂ) (m:=M) (b:=b) u
    let NN:=fun u=>cotypeUniversalIntersection1352 (O u) (O (next u))
    let OO:=fun u=>cotypeUniversalIntersection1352 (O u) (O (out u))
    let _NB:=fun x u=>(NN u).map (eval x)
    let _OB:=fun x u=>(OO u).map (eval x)
    let _MB:=fun x u=>(O u).map (eval x)
    (∀u,2≤d u) → (∀u,d u<b-M (G u)) → (∀u,d u<b-M (out u)) →
    (∀u,b-M (G u)+3≤pc u) → (∀u,0<rem u→2*d u-rem u≤pc u) →
    (∀g,M (prev g)+M g≤c) →
    let g : Fin a→Fin a := id
    let i:=fun l=>G.symm (g l)
    let j:=fun l=>prev (i l)
    let p:=fun l=>prev (g l)
    let _roster:=fun l=>(Finset.univ : Finset (rawBasic0134 (B:=B))).filter
      (fun s=>s.1≠g l ∧ s.1≠p l ∧ s.1≠i l)
    let _free:=fun l=>(Finset.univ : Finset (Σu,Q u⊕T u)).filter
      (fun s=>s.1≠g l ∧ s.1≠p l ∧ s.1≠j l ∧ (s.1≠i l ∨ s.2.isLeft))
    (∀l,0<rem (i l)) → (∀l,0<rem (j l)) → 
    (∀l,pc (i l)+eps (i l)+q (j l)+eps (j l)≤ell (g l)) →
    (∀l,((pc (i l)+eps (i l))*(d (i l)+1)-r (i l))+
      (q (j l)*(d (j l)+1)+eps (j l)*(r (j l)+1))+δ (g l)=K (g l)*ell (g l)) →
    (∀l,(a-4)*K (g l)+pc (j l)≤δ (g l)) →
    (∀l,pc (j l)+(K (g l)-min (K (g l)) (pc (j l)-(d (j l)-r (j l))))*ell (g l)≤δ (g l)) →
    (∀l,δ (g l)=R-M (g l)-M (p l)-pc (i l)-eps (i l)-q (j l)-eps (j l)-σ (g l)) →
    GridSpan a b c R := by
  classical
  intro M next prev out d o q rem eps r pc ell K B Q T F W WP WC OC EC CN V₁ V₂ V₃ CR Raw O NN OO NB OB MB
    hD hK hOut hBasic hMass hC g i j p roster free hi hj hShort h78 hX1a hX1b h75
  obtain ⟨e,star,eZ,marks,hNone,hMarked,hStarless,SY,s,hS,se,hSE,hGen,t,hGood,hPhys⟩ :=
    x2_common_marked_shift_physical_all_g_marks0812 (L:=Fin a) (b:=b) (c:=c) (R:=R)
      ha hk hka hc0 hc1 hc2 G hG y δ σ id
      hD hK hOut hBasic hMass hC hi hj hShort h78 hX1a hX1b h75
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

#print axioms x2_grid_of_all_marked_short0812
end RectangularH3.X2
