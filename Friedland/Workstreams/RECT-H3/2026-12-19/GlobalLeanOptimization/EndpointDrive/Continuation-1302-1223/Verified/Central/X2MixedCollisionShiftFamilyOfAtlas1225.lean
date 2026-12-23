import X2MixedFixedFullGeneric0615
import X2OriginalChartLabels0534
import X2PhysicalCollisionLayout1059
import X2PaperAmbientReceiver0225
import X2CotypeIntersectionNumerator1352
import X2CotypeOriginalThirdSeed1702

namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1 RectangularH3.Contact RectangularH3.EarlyTransport46
open scoped BigOperators

private theorem native_fixed_full_owner_congr0812 {G I J : Type*}
    {B Q T W WP WC : G→Type*}
    [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
    [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
    (R : X2RawReceiver0134 ℂ G I J B Q T W WP WC)
    (s : Finset (rawBasic0134 (B:=B))) (se : Finset (Σu,Q u⊕T u))
    (i j i' j' : G) (hi : i=i') (hj : j=j')
    (h : span ℂ (Set.range (nativeFixedBasicMat0534 R i j s).col) ⊔
      span ℂ (Set.range (fun l : se=>ordinary0134 (R.donor l.val.1) (.inr l.val.2)))=⊤) :
    span ℂ (Set.range (nativeFixedBasicMat0534 R i' j' s).col) ⊔
      span ℂ (Set.range (fun l : se=>ordinary0134 (R.donor l.val.1) (.inr l.val.2)))=⊤ := by
  subst i'
  subst j'
  exact h

/-- Actual cyclic labels, not supplied six embeddings, for the common
covered finite receiver family. The three modular collision equalities
are the exact exclusions needed by this noncolliding physical branch.
The receiver g may be pointed or unpointed. Donor i and j remain marked. All room and Hall budget conditions remain those of the original
integer ledger. -/
theorem x2_mixed_collision_shift_family_of_atlas1225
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
    (∃ (e : ∀u,F u≃W u⊕(WP u⊕OC u)⊕EC u)
      (star : ∀u,Option (Q u⊕T u))
      (eZ : ∀g,Fin c≃(F g⊕F (prev g))⊕Fin (ell g)),
    (∀u,star u=none → eps u=0) ∧
    (∀u,0<rem u→∃ t:T u,star u=some (.inr t)) ∧
    (∀u,rem u=0→star u=none) ∧
    let Rec:=fun t : Raw→ℂ=>decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
    ∀ (idx : Fin 6→Fin a) (hFirst : Function.Injective (idx ∘ Fin.castSucc : Fin 5→Fin a))
      (v : Fin 3) (hCollision : idx 5=idx (Fin.castLE (by decide : 3≤6) v)),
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
      pc i+eps i+q j+eps j≤ell g →
      ((pc i+eps i)*(d i+1)-rem i)+(q j*(d j+1)+eps j*(r j+1))+δ g=K g*ell g →
      (0<rem j→(a-4)*K g+pc j≤δ g) →
      (0<rem j→pc j+(K g-min (K g) (pc j-(d j-r j)))*ell g≤δ g) →
      (rem j=0→(a-3)*K g≤δ g) →
      δ g=R-M g-M p-pc i-eps i-q j-eps j-σ g →
      let SZ:=cotypeOriginalThirdSplit1702 (K:=ℂ) g p (eZ g)
      ∃ SY : YTopSplit0203 ℂ B Q T g (Fin b) (Fin (K g)),
        ∃ s:Finset (rawBasic0134 (B:=B)),s⊆roster ∧
        ∃ se:Finset (Σu,Q u⊕T u),se⊆free ∧
        Generic (fun t : Raw→ℂ => ∃ hp : NativePivotGuard0203 (Rec t) g p SY SZ,
          let R := normalizedPhysicalRow0203 (Rec t) g p SY SZ hp
          span ℂ (Set.range (nativeFixedBasicMat0534 R i j s).col) ⊔
            span ℂ (Set.range (fun l:se=>ordinary0134 (R.donor l.val.1) (.inr l.val.2)))=⊤)) →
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
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro M next prev out d o q rem eps r pc ell K B Q T F W WP WC OC EC CN V₁ V₂ V₃ CR Raw O NN OO NB OB MB
    hAtlas g i j p roster free hShort h78 hX1a hX1b hOrd h75
  obtain ⟨e,star,eZ,hNone,hMarked,hStarless,hEach⟩ := hAtlas
  refine ⟨e,star,eZ,hNone,hMarked,hStarless,?_⟩
  intro Rec SZ
  have hAt (v : Fin a) :
      let ii:=G.symm v
      let jj:=prev ii
      let pp:=prev v
      let Roster:=(Finset.univ : Finset (rawBasic0134 (B:=B))).filter
        (fun s=>s.1≠v ∧ s.1≠pp ∧ s.1≠ii)
      let Free:=(Finset.univ : Finset (Σu,Q u⊕T u)).filter
        (fun s=>s.1≠v ∧ s.1≠pp ∧ s.1≠jj ∧ (s.1≠ii ∨ s.2.isLeft))
      pc ii+eps ii+q jj+eps jj≤ell v →
      ((pc ii+eps ii)*(d ii+1)-rem ii)+(q jj*(d jj+1)+eps jj*(r jj+1))+δ v=K v*ell v →
      (0<rem jj→(a-4)*K v+pc jj≤δ v) →
      (0<rem jj→pc jj+(K v-min (K v) (pc jj-(d jj-r jj)))*ell v≤δ v) →
      (rem jj=0→(a-3)*K v≤δ v) →
      δ v=R-M v-M pp-pc ii-eps ii-q jj-eps jj-σ v →
      let Z:=cotypeOriginalThirdSplit1702 (K:=ℂ) v pp (eZ v)
      ∃ SY : YTopSplit0203 ℂ B Q T v (Fin b) (Fin (K v)),
        ∃ s:Finset (rawBasic0134 (B:=B)),s⊆Roster ∧
        ∃ se:Finset (Σu,Q u⊕T u),se⊆Free ∧
        Generic (fun t : Raw→ℂ=>∃ hp : NativePivotGuard0203 (Rec t) v pp SY Z,
          let R := normalizedPhysicalRow0203 (Rec t) v pp SY Z hp
          span ℂ (Set.range (nativeFixedBasicMat0534 R ii jj s).col) ⊔
            span ℂ (Set.range (fun l:se=>ordinary0134 (R.donor l.val.1) (.inr l.val.2)))=⊤) := by
    obtain ⟨idx,p₀,hFirst,hc0,hc1,hc2,hGidx,hJN,hJO,hIN,hIO,hGN,hGO,hGi,hPN,hGP,hIP,hJP,_⟩ :=
      x2_physical_collision_layout1059 ha hk hka G hG v
    subst v
    intro ii jj pp Roster Free hS hRow hX₁ hX₂ hOrd₁ hDlt Z
    have hiEq : idx 1=ii := G.injective (hGi.trans (G.apply_symm_apply _).symm)
    have hjEq : idx 0=jj := next.injective (hJN.trans (hiEq.trans (next.apply_symm_apply _).symm))
    have hpEq : p₀=pp := next.injective (hPN.trans (next.apply_symm_apply _).symm)
    have hId : idx 1≠pp := hpEq ▸ hIP
    have hJd : idx 0≠pp := hpEq ▸ hJP
    have hGd : idx 3≠pp := hpEq ▸ hGP
    obtain ⟨v₀, hcol⟩ : ∃ v₀ : Fin 3,idx 5=idx (Fin.castLE (by decide : 3≤6) v₀) := by
      rcases hc with h|h|h
      · exact ⟨0,hc0 h⟩
      · exact ⟨1,hc1 h⟩
      · exact ⟨2,hc2 h⟩
    have hAt' := hEach idx hFirst v₀ hcol hJN hJO hIN hIO hGN hGO hGi hGd hId hJd
      (by simpa only [hiEq,hjEq] using hS)
      (by simpa only [hiEq,hjEq] using hRow)
      (by simpa only [hiEq,hjEq] using hX₁)
      (by simpa only [hiEq,hjEq] using hX₂)
      (by simpa only [hiEq,hjEq] using hOrd₁)
      (by simpa only [hiEq,hjEq] using hDlt)
    obtain ⟨SY,s,hS,se,hSE,hGen⟩ := hAt'
    refine ⟨SY,s,by simpa only [hiEq] using hS,se,by simpa only [hiEq,hjEq] using hSE,?_⟩
    refine hGen.mono ?_
    intro t h
    obtain ⟨hp,hSpan⟩ := h
    refine ⟨hp,?_⟩
    let R := normalizedPhysicalRow0203 (Rec t) (idx 3) pp SY Z hp
    exact native_fixed_full_owner_congr0812 R s se (idx 1) (idx 0) ii jj hiEq hjEq hSpan
  have hLocal (l : L) := hAt (g l) (hShort l) (h78 l) (hX1a l) (hX1b l) (hOrd l) (h75 l)
  choose SY s hS se hSE hG' using hLocal
  have hCommon := generic_forall hG'
  exact ⟨SY,s,hS,se,hSE,hCommon,hCommon.nonempty⟩

#print axioms x2_mixed_collision_shift_family_of_atlas1225
end RectangularH3.X2
