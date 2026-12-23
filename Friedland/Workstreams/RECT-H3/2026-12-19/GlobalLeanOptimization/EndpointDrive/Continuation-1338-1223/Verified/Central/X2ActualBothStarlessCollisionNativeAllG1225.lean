import X2OriginalMarkedLedger0534
import X2ActualShortBothStarlessCollisionH0AllG1225
import X2MixedActualFullGuard0411
namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1 RectangularH3.EarlyTransport46 RectangularH3.Contact
open scoped BigOperators
variable {a b R : ℕ} {B Q T : Fin a→Type} {J₀ J : Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [Fintype J₀] [DecidableEq J₀] [Fintype J] [DecidableEq J]
local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "CR" => (Σ u : Fin a,Fin b × Fin (M u))
local notation "CN" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m⊕Fin n)) × (Fin m⊕Fin n)))

/-- Genuine same raw marked-primary/starless-secondary/unpointed receiver
H0 from the actual original integer ledger. The actual physical predecessor
is a separate label, distinct from g,i,j, not forced to equal idx2.
The six geometric labels still need to be distinct. No external
Ui,Ug,P,source-direction family, or rank witness is assumed. -/
theorem x2_actual_both_starless_collision_native_actual_p_allg_guard1225
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (idx : Fin 6→Fin a) (hFirst : Function.Injective (idx ∘ Fin.castSucc : Fin 5→Fin a))
    (t : Fin 3) (hCollision : idx 5=idx (Fin.castLE (by decide : 3≤6) t))
    (hijN : finRotate a (idx 0)=idx 1) (hjO : (G.trans (finRotate a)) (idx 0)=idx 3)
    (hiN : finRotate a (idx 1)=idx 2) (hiO : (G.trans (finRotate a)) (idx 1)=idx 4)
    (hgN : finRotate a (idx 3)=idx 4) (hgO : (G.trans (finRotate a)) (idx 3)=idx 5)
    (hGi : G (idx 1)=idx 3) (actualP : Fin a) (_hpg : finRotate a actualP=idx 3)
    (hgp₀ : idx 3≠actualP) (hip₀ : idx 1≠actualP) (hjp₀ : idx 0≠actualP)
    [IsEmpty (T (idx 0))]
    [IsEmpty (T (idx 1))] (star : ∀u,Option (Q u⊕T u))
    (hsI : star (idx 1)=none) (hsJ : star (idx 0)=none)
    (hn : ∀u,u≠finRotate a u) (ho : ∀u,u≠(G.trans (finRotate a)) u)
    (hno : ∀u,finRotate a u≠(G.trans (finRotate a)) u)
    (y : Fin a→ℕ) :
    let i:=idx 1
    let j:=idx 0
    let g:=idx 3
    let p:=actualP
    let next:=finRotate a
    let out:=G.trans next
    let d:=fun u=>M u+M (next u)-b
    let o:=fun u=>M u+M (out u)-b
    let q:=fun u=>y u/d u
    let rem:=fun u=>y u%d u
    let eps:=fun u=>if rem u=0 then 0 else 1
    let r:=fun u=>if rem u=0 then d u else rem u
    let pc:=fun u=>M u-q u-eps u
    let W:=fun u=>Fin (d u-r u)⊕Fin (r u)
    let WP:=fun u=>Fin (d u-r u)
    let WC:=fun u=>Fin (r u)
    let OC:=fun u=>Fin (o u-(d u-r u))
    let EC:=fun u=>Fin (M u-(d u+o u))
    let V₁:=fun u=>CN (M u) (M (next u))
    let V₂:=fun u=>CN (M u) (M (out u))
    let V₃:=fun u=>Fin (M u)
    let S:=Fin (b-M g)
    (∀u,2≤d u) → (∀u,d u<b-M (G u)) → (∀u,d u<b-M (out u)) →
    (∀u,b-M (G u)+3≤pc u) → (∀u,0<rem u→2*d u-rem u≤pc u) →
    (∀u,Fintype.card (B u)=pc u) → (∀u,Fintype.card (Q u)=q u) →
    (∀u,Fintype.card (T u)=eps u) → (∀u,star u=none → eps u=0) →
    pc i+eps i+q j+eps j≤Fintype.card J →
    ∀ (e : ∀u,F u≃W u⊕(WP u⊕OC u)⊕EC u) (eZ : J₀≃(F g⊕F p)⊕J),
    let O:=fun u=>x2LiteralOwnerMatrix0225 (K:=ℂ) (m:=M) (b:=b) u
    let NN:=fun u=>cotypeUniversalIntersection1352 (O u) (O (next u))
    let OO:=fun u=>cotypeUniversalIntersection1352 (O u) (O (out u))
    let Raw:=CR⊕(Σu,CotypeOwnerSlot1444 (B u) (Q u⊕T u) J₀
      (W u) (WP u) (OC u) (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u))
    let NB:=fun x u=>(NN u).map (eval x)
    let OB:=fun x u=>(OO u).map (eval x)
    let MB:=fun x u=>(O u).map (eval x)
    let SZ:=cotypeOriginalThirdSplit1702 (K:=ℂ) g p eZ
    let _Rec:=fun t : Raw→ℂ=>decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
    ∃ SY : YTopSplit0203 ℂ B Q T g (Fin b) S,
      Generic (fun t : Raw→ℂ =>
        x2MixedNativeGuard0338 star e NB OB MB g p SY SZ (fun x u=>cotypeNeighborQuot1702 x (next u)) t ∧
        (∀ u, Function.Injective (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVec) ∧
        (∀ u v,u≠v → (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range ⊔
          (cotypeOwnerEval1352 (t ∘ Sum.inl) v).mulVecLin.range = ⊤) ∧
        ∀u, Disjoint ((cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range ⊓
          (cotypeOwnerEval1352 (t ∘ Sum.inl) (next u)).mulVecLin.range)
          ((cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range ⊓
            (cotypeOwnerEval1352 (t ∘ Sum.inl) (out u)).mulVecLin.range)) ∧
      ∃ t : Raw→ℂ, (((nativeProfileMatrix0245 g p i j SY (cotypeOriginalThirdSplit1702 (K:=ℂ) g p eZ)
          (∅ : Finset (rawBasic0134 (B:=B)))).map
        (bind₁ (x2CotypeMixedNativeOrigin2253 star e NN OO O))).map (eval t)).rank =
          Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j) := by
  classical
  intro i j g p next out d o q rem eps r pc W WP WC OC EC V₁ V₂ V₃ S
    hD hK hOut hBasic hMass hB hQ hT hNone hShort e eZ O NN OO Raw NB OB MB SZ Rec
  obtain ⟨hM,hPair,_⟩ := x2_paper_floor_cotype2159 ha G hD hOut
  have hBudget := x2_actual_marked_short_budget0450 ha G i j g hGi hijN hjO y hD hK hOut hBasic hMass
  have hDims := x2_original_native_dims0450 ha G y hD hK hOut hBasic hMass
  have hSites (u : Fin a) : Fintype.card (F u)=M u := by
    have hs := (hDims.1 u).2.2.2.2
    change pc u+q u+eps u=M u at hs
    simpa only [Site0203,Fintype.card_sum,hB,hQ,hT,Nat.add_assoc] using hs
  have hRem (u : Fin a) (h : star u=none) : rem u=0 := by
    have he:=hNone u h
    change (if rem u=0 then 0 else 1)=0 at he
    by_contra hn
    rw [if_neg hn] at he
    omega
  have hRj : r j=d j := by simp [r,hRem j hsJ]
  have hRg : r g≤d g := (hDims.1 g).1
  have hNoneG : star g=none → r g=d g := fun h=>by simp [r,hRem g h]
  have hRi : r i=d i := by simp [r,hRem i hsI]
  have hWCard (u : Fin a) : Fintype.card (W u)=d u := by
    simp only [W,Fintype.card_sum,Fintype.card_fin]
    exact Nat.sub_add_cancel (hDims.1 u).1
  have hOCard (u : Fin a) : Fintype.card (WP u⊕OC u)=o u := by
    simp only [WP,OC,Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_sub_of_le (hDims.1 u).2.1
  have hS : Fintype.card S=b-M g := Fintype.card_fin _
  have hSplit : M g+(b-M g)=b := Nat.add_sub_of_le (hM g)
  have hDim : finrank ℂ (Fin b→ℂ)=finrank ℂ ((F g→ℂ)×(S→ℂ)) := by
    rw [Module.finrank_fin_fun,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card,hSites g,hS,hSplit]
  let SY₀ := LinearEquiv.ofFinrankEq (Fin b→ℂ) ((F g→ℂ)×(S→ℂ)) hDim
  let Jref : (F g→ℂ)→ₗ[ℂ](Fin b→ℂ) :=
    SY₀.symm.toLinearMap.comp (LinearMap.inl ℂ (F g→ℂ) (S→ℂ))
  have hTopEq : frameTop0203 SY₀ Jref=LinearMap.id := by
    apply LinearMap.ext
    intro v
    change (SY₀ (SY₀.symm (v,0))).1=v
    rw [SY₀.apply_symm_apply]
  have hTop : Function.Bijective (frameTop0203 SY₀ Jref) := by rw [hTopEq]; exact Function.bijective_id
  let Ug := Jref.range
  let P := actualNormalizedQuot0203 SY₀ Jref hTop
  have hRefI : Function.Injective Jref := fun v w h=>hTop.1 (congrArg (fun x=>(SY₀ x).1) h)
  have hUg : finrank ℂ Ug=M g := by
    change finrank ℂ Jref.range=M g
    rw [LinearMap.finrank_range_of_inj hRefI,Module.finrank_fintype_fun_eq_card,hSites g]
  have hIdim : finrank ℂ (S→ℂ)=b-M g :=
    (Module.finrank_fintype_fun_eq_card ℂ).trans hS
  obtain ⟨hPU,Ui,hUi,hPui⟩ := x2_actual_receiver_plane0450 SY₀ Jref hTop (M i)
    (by rw [hIdim]; exact Nat.sub_le_iff_le_add.mpr (by simpa only [Nat.add_comm] using (hPair g i)))
    (by rw [Module.finrank_fin_fun]; exact hM i)
  have hBsum : Fintype.card (B i)+Fintype.card (T i)+Fintype.card (Q j⊕T j)≤Fintype.card J := by
    simpa only [Fintype.card_sum,hB,hQ,hT,Nat.add_assoc] using hShort
  have hOCj : Fintype.card (OC j)+Fintype.card S=Fintype.card (F j) := by
    have he := hDims.2.2 j g hjO
    change d j-r j+(o j-(d j-r j))+(b-M g)=M j at he
    rw [hRj,Nat.sub_self,zero_add] at he
    simpa only [OC,hRj,Nat.sub_self,Nat.sub_zero,Fintype.card_fin,hS,hSites] using he
  have hCardJ : Fintype.card (W j)≤Fintype.card (B j) := by
    rw [hWCard,hB]
    exact hBudget.hgtj.le
  let emb : W j ↪ B j :=
    (Fintype.equivFin (W j)).toEmbedding.trans
      ((Fin.castLEEmb hCardJ).trans (Fintype.equivFin (B j)).symm.toEmbedding)
  let v : W j→B j→ℂ := (Pi.basisFun ℂ (B j)) ∘ emb
  have hv : LinearIndependent ℂ v := (Pi.basisFun ℂ (B j)).linearIndependent.comp _ emb.injective
  have hNone' (u : Fin a) (h : star u=none) : IsEmpty (WP u) := by
    have he : r u=d u := by simp [r,hRem u h]
    change IsEmpty (Fin (d u-r u))
    rw [he,Nat.sub_self]
    infer_instance
  have hDcap (u : Fin a) : Fintype.card (WP u)≤Fintype.card (W u) := by
    rw [hWCard]
    simp [WP]
  have hBcap (u : Fin a) : Fintype.card (W u)+Fintype.card (WP u)≤Fintype.card (B u) := by
    have hFloor := x2_paper_floor_marked_inputs2159 (y:=y u) ha u (G u)
      (hPair u (next u)) (hPair u (out u)) (hD u) (hK u) (hOut u) (hBasic u) (hMass u)
    have hh := hFloor.2.2.2.2.2.1
    change 2*d u-r u≤pc u at hh
    rw [hWCard,hB]
    simp only [WP,Fintype.card_fin]
    have hr : r u≤d u := (hDims.1 u).1
    omega
  have hgp : g≠p := hgp₀
  obtain ⟨SY,hTop',hGuard⟩ := x2_mixed_actual_full_guard0411 (WC:=WC) (J₀:=J₀) ha G hn ho hno
    hD hOut star hNone' e hWCard hOCard (fun u=>(hSites u).symm) hDcap hBcap
    g p hgp SZ (fun _ : Unit=>Jref) (fun _=>hRefI)
  refine ⟨SY,hGuard,?_⟩
  exact x2_actual_short_both_starless_collision_H0_allg1225 (OC:=OC) (EC:=EC) (IZ:=S)
    ha G idx hFirst t hCollision hijN hjO hiN hiO hgN hgO p hgp hip₀ hjp₀ hD hOut d r (o i)
    hBudget.hr hRj hRg hRi star hsI hsJ hNoneG
    (by rw [hB];exact hBudget.hbud) (by rw [hB];exact hBudget.hgt)
    (by rw [hSites];exact hBudget.hCap) hBudget.hSmall
    (fun _=>0) (fun _=>0) Ui Ug P hPU hPui
    (by rw [hUi,Module.finrank_fintype_fun_eq_card,hSites])
    (by rw [hIdim];simpa only [Nat.add_comm] using hBudget.hK) hBsum
    (by rw [←hiN]; exact hBudget.hW) (by rw [←hiO]; exact hBudget.hN)
    (by rw [←hiN,Module.finrank_fin_fun,hUi];exact hBudget.hNextDim)
    (by rw [←hiO,Module.finrank_fin_fun,hUi];exact hBudget.hOutDim)
    (by rw [hUg,hUi];exact hBudget.hPos)
    (hSites j) hUi hUg (by rw [hIdim];exact hBudget.hRoomj)
    (by rw [hIdim,Module.finrank_fintype_fun_eq_card,hSites];exact hBudget.hKj)
    (by change M j+M (next j)-b=_;rw [hijN])
    e SY eZ Jref rfl (hTop' ()) (by simpa only [Fintype.card_sum] using hOCard i) hOCj
    (by
      rw [hB]
      have hFloor := x2_paper_floor_marked_inputs2159 (y:=y g) ha g (G g)
        (hPair g (next g)) (hPair g (out g)) (hD g) (hK g) (hOut g) (hBasic g) (hMass g)
      exact hFloor.2.2.2.2.2.1)
    (by rw [hB];exact (hDims.1 g).2.2.2.1)
    (by rw [hWCard,←hgN]) (by rw [hOCard,←hgO])
    (hSites g).symm v hv
#print axioms x2_actual_both_starless_collision_native_actual_p_allg_guard1225
end RectangularH3.X2
