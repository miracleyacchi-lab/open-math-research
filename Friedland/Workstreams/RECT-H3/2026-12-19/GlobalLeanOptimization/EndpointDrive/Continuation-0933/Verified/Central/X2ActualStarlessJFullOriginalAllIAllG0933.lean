import X2ActualStarlessJNativeActualPAllGGuard0933
import X2ActualBothStarlessNativeActualPAllGGuard0933
import X2StarlessSelectedRawOpen0933
import X2OrdinarySelectedAugRank0853
import X2StarlessJOrdinaryBudget0853
import X2OrdinaryAllRosterBudget0853
import X2ActualMarkedShortFullExit0615
import X2OriginalExtraRoster0615
import X2OriginalMarkedLedger0534
import X2MarkedOriginalRosterCounts0534
import X2H0Card0134
namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1 RectangularH3.EarlyTransport46 RectangularH3.Contact
open scoped BigOperators
variable {a b R : ℕ} {B Q T : Fin a→Type} {J₀ J : Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [Fintype J₀] [DecidableEq J₀] [Fintype J] [DecidableEq J]
local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "SL" => x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)
local notation "CR" => (Σ u : Fin a,Fin b × Fin (M u))
local notation "CN" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

/-- The marked-short original receiver INCLUDING all actual nonbasic remainder
columns. The exact (75) deficit ledger supplies the full available roster
capacity, instead of requiring δ≤basic.card. Extra columns use the actual
full owner and the common source deformation, not arbitrary vectors. -/
theorem x2_actual_starless_j_full_original_alli_allg0933
    (ha : 7≤a) (G : Equiv.Perm (Fin a)) (idx : Fin 6↪Fin a)
    (hijN : finRotate a (idx 0)=idx 1) (hjO : (G.trans (finRotate a)) (idx 0)=idx 3)
    (hiN : finRotate a (idx 1)=idx 2) (hiO : (G.trans (finRotate a)) (idx 1)=idx 4)
    (hgN : finRotate a (idx 3)=idx 4) (hgO : (G.trans (finRotate a)) (idx 3)=idx 5)
    (hGi : G (idx 1)=idx 3)
    (p : Fin a) (hp : finRotate a p=idx 3) (hgp : idx 3≠p) (hip : idx 1≠p) (hjp : idx 0≠p)
    [IsEmpty (T (idx 0))]
    (star : ∀u,Option (Q u⊕T u))
    (hsJ : star (idx 0)=none)
    (hn : ∀u,u≠finRotate a u) (ho : ∀u,u≠(G.trans (finRotate a)) u)
    (hno : ∀u,finRotate a u≠(G.trans (finRotate a)) u)
    (y : Fin a→ℕ) (δ σ : ℕ) :
    let i := idx 1
    let j := idx 0
    let g := idx 3
    let next := finRotate a
    let out := G.trans next
    let d := fun u=>M u+M (next u)-b
    let o := fun u=>M u+M (out u)-b
    let q := fun u=>y u/d u
    let rem := fun u=>y u%d u
    let eps := fun u=>if rem u=0 then 0 else 1
    let r := fun u=>if rem u=0 then d u else rem u
    let pc := fun u=>M u-q u-eps u
    let W := fun u=>Fin (d u-r u)⊕Fin (r u)
    let WP := fun u=>Fin (d u-r u)
    let WC := fun u=>Fin (r u)
    let OC := fun u=>Fin (o u-(d u-r u))
    let EC := fun u=>Fin (M u-(d u+o u))
    let V₁ := fun u=>CN (M u) (M (next u))
    let V₂ := fun u=>CN (M u) (M (out u))
    let V₃ := fun u=>Fin (M u)
    let S := Fin (b-M g)
    let roster := (Finset.univ : Finset (rawBasic0134 (B:=B))).filter (fun l=>l.1≠g ∧ l.1≠p ∧ l.1≠i)
    let free := (Finset.univ : Finset (Σu,Q u⊕T u)).filter (fun l=>l.1≠g ∧ l.1≠p ∧ l.1≠j ∧
      (l.1≠i ∨ l.2.isLeft))
    (∀u,2≤d u) → (∀u,d u<b-M (G u)) → (∀u,d u<b-M (out u)) →
    (∀u,b-M (G u)+3≤pc u) → (∀u,0<rem u→2*d u-rem u≤pc u) →
    (∀u,Fintype.card (B u)=pc u) → (∀u,Fintype.card (Q u)=q u) →
    (∀u,Fintype.card (T u)=eps u) → (∀u,star u=none → eps u=0) →
    (rem i=0→star i=none) →
    (0<rem i→∃ starI : T i,star i=some (.inr starI)) →
    pc i+eps i+q j+eps j≤Fintype.card J →
    ((pc i+eps i)*(d i+1)-rem i) + (q j*(d j+1)+eps j*(r j+1)) + δ =
      (b-M g)*Fintype.card J →
    (a-3)*(b-M g)≤δ →
    δ=R-M g-M p-pc i-eps i-q j-eps j-σ →
    ∀ (e : ∀u,F u ≃ W u⊕(WP u⊕OC u)⊕EC u) (eZ : J₀ ≃ (F g⊕F p)⊕J),
    let O := fun u=>x2LiteralOwnerMatrix0225 (K:=ℂ) (m:=M) (b:=b) u
    let NN := fun u=>cotypeUniversalIntersection1352 (O u) (O (next u))
    let OO := fun u=>cotypeUniversalIntersection1352 (O u) (O (out u))
    let NB := fun x u=>(NN u).map (eval x)
    let OB := fun x u=>(OO u).map (eval x)
    let MB := fun x u=>(O u).map (eval x)
    let SZ := cotypeOriginalThirdSplit1702 (K:=ℂ) g p eZ
    let Raw := CR ⊕ (Σu,CotypeOwnerSlot1444 (B u) (Q u⊕T u) J₀ (W u) (WP u) (OC u) (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u))
    let Rec := fun t : Raw→ℂ => decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
    ∃ (SY : YTopSplit0203 ℂ B Q T g (Fin b) S) (t : Raw→ℂ),
      ∃ h : NativePivotGuard0203 (Rec t) g p SY SZ, ∃ s : Finset (rawBasic0134 (B:=B)), s⊆roster ∧
        ∃ se : Finset (Σu,Q u⊕T u), se⊆free ∧
        let R := normalizedPhysicalRow0203 (Rec t) g p SY SZ h
        Submodule.span ℂ (Set.range (nativeFixedBasicMat0534 R i j s).col) ⊔
          Submodule.span ℂ (Set.range (fun l : se=>ordinary0134 (R.donor l.val.1) (.inr l.val.2)))=⊤ := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro i j g next out d o q rem eps r pc W WP WC OC EC V₁ V₂ V₃ S roster free
    hD hK hOut hBasic hMass hB hQ hT hNone hSI0 hSI1 hShort h78 h75b h75 e eZ O NN OO NB OB MB SZ Raw Rec
  have ha₀ : 0<a := by omega
  obtain ⟨hM,hPair,_⟩ := x2_paper_floor_cotype2159 ha₀ G hD hOut
  have hFloor (u : Fin a) := x2_paper_floor_marked_inputs2159 (y:=y u) ha₀ u (G u)
      (hPair u (next u)) (hPair u (out u))
      (hD u) (hK u) (hOut u) (hBasic u) (hMass u)
  have hDims := x2_original_native_dims0450 ha₀ G y hD hK hOut hBasic hMass
  have hR (u : Fin a) : r u≤d u := (hDims.1 u).1
  have hBcap (u : Fin a) : Fintype.card (W u)+Fintype.card (WP u)≤Fintype.card (B u) := by
    have hb := (hFloor u).2.2.2.2.2.1
    change 2*d u-r u≤pc u at hb
    simp only [W,WP,Fintype.card_sum,Fintype.card_fin,hB]
    have hr:=hR u
    omega
  have hSmall (u : Fin a) : d u-r u≤o u := (hDims.1 u).2.1
  have hSites (u : Fin a) : Fintype.card (F u)=M u := by
    have hs := (hDims.1 u).2.2.2.2
    change pc u+q u+eps u=M u at hs
    simpa only [Site0203,Fintype.card_sum,hB,hQ,hT,Nat.add_assoc] using hs
  have hA (u : Fin a) : Fintype.card (W u)=d u := by
    simp [W,Nat.sub_add_cancel (hR u)]
  have hO (u : Fin a) : Fintype.card (WP u⊕OC u)=o u := by
    simp only [WP,OC,Fintype.card_sum,Fintype.card_fin]
    have hh:=hSmall u
    omega
  have hDcap (u : Fin a) : Fintype.card (WP u)≤Fintype.card (W u) := by
    rw [hA]
    simp [WP]
  have hRnone (u : Fin a) (hu : star u=none) : r u=d u := by
    have hz : rem u=0 := by
      have hh:=hNone u hu
      by_contra h
      change (if rem u=0 then 0 else 1)=0 at hh
      simp [h] at hh
    change (if rem u=0 then d u else rem u)=d u
    rw [if_pos hz]
  have hNone' (u : Fin a) (hu : star u=none) : IsEmpty (WP u) := by
    change IsEmpty (Fin (d u-r u))
    rw [hRnone u hu,Nat.sub_self]
    infer_instance
  have hS : Fintype.card S=b-M g := by simp [S]
  have hOrd (u : {u : Fin a // u≠g ∧ u≠p ∧ u≠i}) :
      Fintype.card S≤Fintype.card (B u.1) := by
    rw [hB,hS]
    have hgLo := (balanced_owner_bounds100 ha₀ (R:=R) g).1
    have hGuHi := (balanced_owner_bounds100 ha₀ (R:=R) (G u.1)).2
    have hh := hBasic u.1
    change R/a≤M g at hgLo
    change M (G u.1)≤R/a+1 at hGuHi
    change b-M (G u.1)+3≤pc u.1 at hh
    omega
  have h0Eq :
    Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j) =
      ((pc i+eps i)*(d i+1)-rem i)+(q j*(d j+1)+eps j*(r j+1)) := by
    have hPcard : Fintype.card (PrimaryMark0134 (B i) (T i) (W i) (WP i)) =
        (pc i+eps i)*(d i+1)-rem i := by
      by_cases hrem : rem i=0
      · have hEps : eps i=0 := by simp [eps,hrem]
        have hTc : Fintype.card (T i)=0 := (hT i).trans hEps
        rw [primary_card0134,hTc,hB,hA,hEps,hrem,Nat.sub_zero]
        ring
      · have hEps : eps i=1 := by simp [eps,hrem]
        have hRt : r i=rem i := by simp [r,hrem]
        have hp := primary_count_equation78_0134 (B:=B i) (T:=T i) (W:=W i) (WP:=WP i) (r i)
          (by rw [hT,hEps]) (by rw [hA];exact hR i)
          (by intro h; rw [hT,hEps] at h; omega) (by simp [WP,hA])
        rw [hp,hB,hT,hA,hRt]
    have hScard := @secondary_card0134 (Q j) (T j) (W j) (WC j) _ _ _ _
    simp only [coreMark0134,Fintype.card_sum,hPcard,hScard,hQ,hT,hA,WC,Fintype.card_fin]
  let h0 := Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j)
  have hδ : h0+δ=(b-M g)*Fintype.card J := by
    change Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j)+δ=_
    rw [h0Eq]
    exact h78
  have hij : i≠j := fun h=>(by decide : (1 : Fin 6)≠0) (idx.injective h)
  have hig : i≠g := fun h=>(by decide : (1 : Fin 6)≠3) (idx.injective h)
  have hjg : j≠g := fun h=>(by decide : (0 : Fin 6)≠3) (idx.injective h)
  let L := {u : Fin a // u≠g ∧ u≠p ∧ u≠i}
  let active := fun u : Fin a=>decide (u≠g ∧ u≠p ∧ u≠i)
  let sr := roster.filter (fun l=>l.1=j)
  have hSr : sr.card=Fintype.card (B j) := 
    (x2_original_roster_budget_count0534 (B:=B) g p i j hgp hig hip hjg hjp hij.symm (b-M g)).1
  obtain ⟨_,_,hCoreJ⟩ := x2_starless_j_ordinary_budget0853 ha G y j g δ h0 (Fintype.card J)
    hD hOut h75b hδ
  have hCharge : (∑u : Fin a,if active u then b-M g else ownerCounts0113 Sigma.fst roster u)=(a-3)*(b-M g) := by
    simpa only [Fintype.card_fin] using (x2_ordinary_all_roster_budget0853 (B:=B) g p i hgp hig hip (b-M g))
  have hCharge'' : (∑u : Fin a,if active u then Fintype.card S else ownerCounts0113 Sigma.fst roster u)≤
      Fintype.card S*Fintype.card J-h0 := by
    rw [hS,hCharge]
    omega
  have hCardLedger (u : Fin a) :
      Fintype.card (B u)+Fintype.card (Q u)+Fintype.card (T u)=M u := by
    rw [hB,hQ,hT]
    exact (hDims.1 u).2.2.2.2
  have hCapacity := (x2_original_extra_roster_capacity0615 ha₀ g p i j hgp hig hip hjg hjp hij.symm
    hCardLedger δ σ).2 (by simpa only [hB,hQ,hT] using h75)
  change δ≤roster.card+free.card at hCapacity
  have hEnough' : Fintype.card S*Fintype.card J-h0≤roster.card+free.card := by
    rw [hS]
    omega
  have hInput : ∃ SY : YTopSplit0203 ℂ B Q T g (Fin b) S,
      Generic (fun t : Raw→ℂ =>
        x2MixedNativeGuard0338 star e NB OB MB g p SY SZ (fun x u=>cotypeNeighborQuot1702 x (next u)) t ∧
        (∀ u, Function.Injective (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVec) ∧
        (∀ u v,u≠v → (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range ⊔
          (cotypeOwnerEval1352 (t ∘ Sum.inl) v).mulVecLin.range = ⊤) ∧
        ∀u, Disjoint ((cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range ⊓
          (cotypeOwnerEval1352 (t ∘ Sum.inl) (next u)).mulVecLin.range)
          ((cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range ⊓
            (cotypeOwnerEval1352 (t ∘ Sum.inl) (out u)).mulVecLin.range)) ∧
      ∃ t : Raw→ℂ, (((nativeProfileMatrix0245 g p i j SY SZ
          (∅ : Finset (rawBasic0134 (B:=B)))).map
        (bind₁ (x2CotypeMixedNativeOrigin2253 star e NN OO O))).map (eval t)).rank=h0 := by
    by_cases hi : rem i=0
    · have hc : Fintype.card (T i)=0 := (hT i).trans (by simp [eps,hi])
      let _ : IsEmpty (T i) := ⟨fun t=>by
        have hpos : 0<Fintype.card (T i) := Fintype.card_pos_iff.mpr ⟨t⟩
        omega⟩
      exact x2_actual_both_starless_native_actual_p_allg_guard0933
        ha₀ G idx hijN hjO hiN hiO hgN hgO hGi p hp hgp hip hjp star (hSI0 hi) hsJ hn ho hno
        y hD hK hOut hBasic hMass hB hQ hT hNone hShort e eZ
    · obtain ⟨si,hsi⟩ := hSI1 (Nat.pos_of_ne_zero hi)
      exact x2_actual_starless_j_native_actual_p_allg_guard0933
        ha₀ G idx hijN hjO hiN hiO hgN hgO hGi p hp hgp hip hjp si star hsi hsJ hn ho hno
        y hD hK hOut hBasic hMass hB hQ hT hNone hShort e eZ
  obtain ⟨SY,hGuard,t,hCore⟩ := hInput
  have hG := hGuard.mono (fun _ h=>h.1)
  let Urow (t : Raw→ℂ) u := (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range
  have hAmb : Generic (fun t : Raw→ℂ =>
      (∀u,Function.Injective (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVec) ∧
      (∀u,Urow t u⊔Urow t (next u)=⊤) ∧
      (∀u,Urow t u⊔Urow t (out u)=⊤) ∧
      (∀u,Disjoint (Urow t u⊓Urow t (next u)) (Urow t u⊓Urow t (out u)))) :=
    hGuard.mono (fun t h=>⟨h.2.1,(fun u=>h.2.2.1 u _ (hn u)),(fun u=>h.2.2.1 u _ (ho u)),h.2.2.2⟩)
  let owner : L→Fin a := Subtype.val
  let pick : ∀l:L,S↪B (owner l) := fun l=>Classical.choice (Function.Embedding.nonempty_of_card_le (hOrd l))
  let ρ : Fin b≃Fin (M g)⊕S := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin,S]; have :=hM g;omega)
  let orig := x2CotypeMixedNativeOrigin2253 (WC:=WC) (J₀:=J₀) star e NN OO O
  let Y (l : L) : Matrix (Fin b) S (MvPolynomial Raw ℂ) :=
    fun row h=>orig (.y (owner l) (.inl (pick l h)) row)
  let U : Matrix (Fin b) (Fin (M g)) (MvPolynomial Raw ℂ) := (O g).map (rename Sum.inl)
  let lj : L := ⟨j,hjg,hjp,hij.symm⟩
  let _ : IsEmpty (WP j) := hNone' j hsJ
  have hCardW : Fintype.card (W j)≤Fintype.card (B j) := by
    have hb := hBcap j
    omega
  let emb : W j ↪ B j := Classical.choice (Function.Embedding.nonempty_of_card_le hCardW)
  let v : W j→B j→ℂ := (Pi.basisFun ℂ (B j)) ∘ emb
  have hv : LinearIndependent ℂ v := (Pi.basisFun ℂ (B j)).linearIndependent.comp _ emb.injective
  have hAj : Fintype.card (W j)=M j+M (next j)-b := hA j
  have hOj : Fintype.card (WP j⊕OC j)=M j+M (out j)-b := hO j
  have hDetJ : Generic (fun t : Raw→ℂ=>eval t (((Matrix.fromCols U (Y lj)).submatrix ρ.symm _root_.id).det)≠0) :=
    x2_starless_selected_raw_open0933 (WC:=WC) (J₀:=J₀) ha₀ G j g hjO
      (hn j) (ho j) (hno j) hD hOut star hsJ e hAj hOj (hSites j).symm (hSites g).symm v hv (pick lj) ρ SY
  have hDet (l : L) : Generic (fun t : Raw→ℂ=>eval t (((Matrix.fromCols U (Y l)).submatrix ρ.symm _root_.id).det)≠0) := by
    by_cases he : l=lj
    · rw [he]; exact hDetJ
    · let u := owner l
      have huj : u≠j := fun h=>he (Subtype.ext h)
      have hgn : next u≠g := by
        intro hh
        exact l.2.2.1 (next.injective (hh.trans hp.symm))
      have hgo : out u≠g := by
        intro hh
        exact huj (out.injective (hh.trans hjO.symm))
      cases hs : star u with
      | none =>
        let _ : IsEmpty (WP u) := hNone' u hs
        exact x2_ordinary_none_block_generic0338 ha₀ G g u l.2.1 hgn hgo (hn u) (ho u)
          (hno u) hD hOut star hs e (by have :=hBcap u;omega) (hA u) (hO u) (hSites u).symm (pick l) ρ
      | some q =>
        obtain ⟨f : WP u↪W u⟩ := Function.Embedding.nonempty_of_card_le (hDcap u)
        have hBC : Fintype.card (W u⊕WP u)≤Fintype.card (B u) := by rw [Fintype.card_sum]; exact hBcap u
        obtain ⟨basis⟩ := Function.Embedding.nonempty_of_card_le hBC
        exact x2_ordinary_pointed_block_generic0338 ha₀ G g u l.2.1 hgn hgo (hn u) (ho u)
          (hno u) hD hOut star q hs e f basis (hA u) (hO u) (hSites u).symm (pick l) ρ
  have hMem (l : rawBasic0134 (B:=B)) : l∈roster ↔ l.1≠g ∧ l.1≠p ∧ l.1≠i := by simp [roster]
  have hPick : ∀l h,(⟨owner l,pick l h⟩ : rawBasic0134 (B:=B))∈roster := fun l h=>
    (hMem _).mpr ⟨l.2.1,l.2.2.1,l.2.2.2⟩
  have hActive : ∀u,active u=true→∃l,owner l=u := by
    intro u hu
    exact ⟨⟨u,of_decide_eq_true hu⟩,rfl⟩
  have hExcluded : ∀u,u≠j → active u=false → ownerCounts0113 Sigma.fst roster u=0 := by
    intro u hu hf
    change (roster.filter (fun l=>l.1=u)).card=0
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨hl,hlu⟩:=Finset.mem_filter.mp hl
    have he := (hMem l).mp hl
    have hTrue : active u=true := decide_eq_true ⟨hlu ▸ he.1,hlu ▸ he.2.1,hlu ▸ he.2.2⟩
    rw [hf] at hTrue
    exact Bool.false_ne_true hTrue
  have hFreeMem (l : Σu,Q u⊕T u) : l∈free ↔ l.1≠g ∧ l.1≠p ∧ l.1≠j ∧
      l.2.elim (fun _=>True) (fun _=>l.1≠i) := by
    rcases l with ⟨u,l⟩
    cases l <;> simp [free]
  have hFull : Generic (fun t : Raw→ℂ=>
      (∀u,Function.Injective (nativeFullY0203 ((Rec t).donor u))) ∧
      (∀u,u≠g→Urow t u⊔Urow t g=⊤)) :=
    (x2_actual_full_owner_rank_generic0615 (WC:=WC) (J₀:=J₀) ha₀ G hn ho hno hD hOut star hNone' e hA hO
      (fun u=>(hSites u).symm) hDcap hBcap).mono
      (fun _ h=>⟨h.1,fun u hu=>h.2.2 u g hu⟩)
  obtain ⟨tj,hAll,hDJ⟩ := (hGuard.and hDetJ).nonempty
  have hpj : NativePivotGuard0203 (Rec tj) g p SY SZ := hAll.1.2.2.1
  have hRankJ := x2_ordinary_selected_aug_rank0853 next out star e hSites g p i j SY SZ (pick lj) ρ roster
    (hPick lj) tj hAll.2.1 (hAll.2.2.1 g _ (hn g)) (hAll.2.2.1 g _ (ho g)) hpj hDJ
  change (((nativeProfileMatrix0245 g p i j SY SZ sr).map (bind₁ orig)).map (eval tj)).rank=Fintype.card S*Fintype.card J at hRankJ
  have hAug : h0+sr.card≤(((nativeProfileMatrix0245 g p i j SY SZ sr).map (bind₁ orig)).map (eval tj)).rank := by
    rw [hRankJ,hSr,hB,hS]
    exact hCoreJ
  obtain ⟨t₁,hp₁,s,hs,hS₁,hOnto,hNeed⟩ :=
    x2_mixed_maximal_basic_carry_inputs0615 next out star e hSites g p i j SY SZ roster owner pick ρ
      hPick active hActive hExcluded
      (fun l hl=>((hMem l).mp hl).1)
      (fun l hl=>((hMem l).mp hl).2.1)
      (fun l hl=>((hMem l).mp hl).2.2)
      free (fun l hl=>((hFreeMem l).mp hl).1)
      hG hAmb ⟨t,hCore.ge⟩ ⟨tj,hAug⟩ hDet hCharge'' hFull hEnough'
  obtain ⟨se,hse,t₂,_,hp₂,_,_,hSpan⟩ := x2_native_residual_carry0615 star e NB OB MB t₁ g p i j SY SZ s free
    (fun l hl=>((hFreeMem l).mp hl).1) (fun l hl=>((hFreeMem l).mp hl).2.1)
    (fun l hl=>((hFreeMem l).mp hl).2.2.1)
    (fun q hq=>((hFreeMem _).mp hq).2.2.2 rfl)
    hp₁ hS₁ hOnto hNeed
  exact ⟨SY,t₂,hp₂,s,hs,se,hse,hSpan⟩
#print axioms x2_actual_starless_j_full_original_alli_allg0933
end RectangularH3.X2
