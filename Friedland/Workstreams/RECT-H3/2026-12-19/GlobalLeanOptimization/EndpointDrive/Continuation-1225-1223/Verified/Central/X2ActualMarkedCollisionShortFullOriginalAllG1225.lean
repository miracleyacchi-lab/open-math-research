import X2ActualMarkedCollisionShortFullExitAllG1225
import X2MarkedCollisionNextRecord1140
import X2MarkedCollisionJRecord1059
import X2MarkedCollisionIOriginalInput1140
import X2OriginalExtraRoster0615
import X2OriginalMarkedLedger0534
import X2MarkedOriginalRosterCounts0534
import X2H0Card0134
namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1 RectangularH3.EarlyTransport46
open scoped BigOperators
variable {a b R : ℕ} {B Q T : Fin a→Type} {IZ J₀ J : Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [Fintype IZ] [Fintype J₀] [DecidableEq J₀] [Fintype J] [DecidableEq J]
local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "SL" => x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)
local notation "CR" => (Σ u : Fin a,Fin b × Fin (M u))
local notation "CN" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

private theorem collision_budget1225 (b mi mg mn mt : ℕ)
    (h1 : b≤mi+mn) (h2 : b≤mg+mn) (h3 : b≤mg+mt)
    (h4 : mg+mn-b<b-mt) : mi+mn-b+(mg+mt-b)≤mi := by omega

/-- The marked-short original receiver INCLUDING all actual nonbasic remainder
columns. The exact (75) deficit ledger supplies the full available roster
capacity, instead of requiring δ≤basic.card. Extra columns use the actual
full owner and the common source deformation, not arbitrary vectors. -/
theorem x2_actual_marked_collision_short_full_original_allg1225
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (idx : Fin 6→Fin a)
    (hFirst : Function.Injective (idx ∘ Fin.castSucc : Fin 5→Fin a)) (hCollision : idx 5=idx 0 ∨ idx 5=idx 1 ∨ idx 5=idx 2)
    (hijN : finRotate a (idx 0)=idx 1) (hjO : (G.trans (finRotate a)) (idx 0)=idx 3)
    (hiN : finRotate a (idx 1)=idx 2) (hiO : (G.trans (finRotate a)) (idx 1)=idx 4)
    (hgN : finRotate a (idx 3)=idx 4) (hgO : (G.trans (finRotate a)) (idx 3)=idx 5)
    (hGi : G (idx 1)=idx 3)
    (p : Fin a) (hp : finRotate a p=idx 3) (hgp : idx 3≠p) (hip : idx 1≠p) (hjp : idx 0≠p)
    [Subsingleton (T (idx 0))]
    (starI : T (idx 1)) (starJ : T (idx 0)) (star : ∀u,Option (Q u⊕T u))
    (hsI : star (idx 1)=some (.inr starI)) (hsJ : star (idx 0)=some (.inr starJ))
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
    (∀u,Fintype.card (T u)=eps u) → (∀u,star u=none→eps u=0) →
    Fintype.card IZ=b-M g →
    pc i+eps i+q j+eps j≤Fintype.card J →
    ((pc i+eps i)*(d i+1)-r i) + (q j*(d j+1)+eps j*(r j+1)) + δ =
      (b-M g)*Fintype.card J →
    (a-4)*(b-M g)+pc j≤δ →
    pc j + ((b-M g)-min (b-M g) (pc j-(d j-r j)))*Fintype.card J≤δ →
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
    hD hK hOut hBasic hMass hB hQ hT hNone hIZ hShort h78 hX1a hX1b h75 e eZ O NN OO NB OB MB SZ Raw Rec
  obtain ⟨hM,hPair,_⟩ := x2_paper_floor_cotype2159 ha G hD hOut
  have hFloor (u : Fin a) := x2_paper_floor_marked_inputs2159 (y:=y u) ha u (G u)
      (hPair u (next u)) (hPair u (out u))
      (hD u) (hK u) (hOut u) (hBasic u) (hMass u)
  have hDims := x2_original_native_dims0450 ha G y hD hK hOut hBasic hMass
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
  have hOCi : Fintype.card (WP i)+Fintype.card (OC i)=o i := by
    simpa only [Fintype.card_sum] using hO i
  have hOCj : Fintype.card (WP j)+Fintype.card (OC j)+Fintype.card IZ=Fintype.card (F j) := by
    rw [hIZ,hSites]
    simpa only [WP,OC,Fintype.card_fin] using (hDims.2.2 j g hjO)
  have hS : Fintype.card S=b-M g := by simp [S]
  have hOrd (u : {u : Fin a // u≠g ∧ u≠p ∧ u≠i ∧ u≠j}) :
      Fintype.card S≤Fintype.card (B u.1) := by
    rw [hB,hS]
    have hgLo := (balanced_owner_bounds100 ha (R:=R) g).1
    have hGuHi := (balanced_owner_bounds100 ha (R:=R) (G u.1)).2
    have hh := hBasic u.1
    change R/a≤M g at hgLo
    change M (G u.1)≤R/a+1 at hGuHi
    change b-M (G u.1)+3≤pc u.1 at hh
    omega
  have h0Eq :
    Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j) =
      ((pc i+eps i)*(d i+1)-r i)+(q j*(d j+1)+eps j*(r j+1)) := by
    have hTpos : 0<Fintype.card (T i) := Fintype.card_pos_iff.mpr ⟨starI⟩
    have hTle : Fintype.card (T i)≤1 := by
      rw [hT]; change (if rem i=0 then 0 else 1)≤1
      split <;> omega
    have hPcard : Fintype.card (PrimaryMark0134 (B i) (T i) (W i) (WP i)) =
        (Fintype.card (B i)+Fintype.card (T i))*(Fintype.card (W i)+1)-r i :=
      primary_count_equation78_0134 (r i) hTle (by rw [hA];exact hR i)
        (by intro h;omega) (by simp [WP,hA])
    have hScard := @secondary_card0134 (Q j) (T j) (W j) (WC j) _ _ _ _
    simp only [coreMark0134,Fintype.card_sum,hPcard,hScard,hB,hQ,hT,hA,WC,Fintype.card_fin]
  let h0 := Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j)
  have hδ : h0+δ=(b-M g)*Fintype.card J := by
    change Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j)+δ=_
    rw [h0Eq]
    exact h78
  have hij : i≠j := fun h=>(by decide : (1 : Fin 5)≠0) (hFirst h)
  have hig : i≠g := fun h=>(by decide : (1 : Fin 5)≠3) (hFirst h)
  have hjg : j≠g := fun h=>(by decide : (0 : Fin 5)≠3) (hFirst h)
  obtain ⟨hSr,hCharge⟩ := x2_original_roster_budget_count0534 (B:=B) g p i j hgp hig hip hjg hjp hij.symm (b-M g)
  change (roster.filter (fun l=>l.1=j)).card=Fintype.card (B j) at hSr
  change (∑u : Fin a, if decide (u≠g∧u≠p∧u≠i∧u≠j) then b-M g else ownerCounts0113 Sigma.fst roster u)=(Fintype.card (Fin a)-4)*(b-M g)+Fintype.card (B j) at hCharge
  obtain ⟨hEx,hCharge'⟩ := x2_marked_x1_numeric_budget0534 a (b-M g) (Fintype.card J) h0 (pc j) (d j) (r j) δ
    hδ hX1a hX1b
  have hEx' : h0+(roster.filter (fun l=>l.1=j)).card ≤
      min (finrank ℂ (IZ→ℂ)) (Fintype.card (B j)-(d j-r j))*Fintype.card J := by
    rw [hSr,hB,Module.finrank_fintype_fun_eq_card,hIZ]
    exact hEx
  have hCharge'' : (∑u : Fin a, if decide (u≠g∧u≠p∧u≠i∧u≠j)
      then Fintype.card S else ownerCounts0113 Sigma.fst roster u)≤
      Fintype.card S*Fintype.card J-h0 := by
    rw [hS,hCharge,Fintype.card_fin,hB]
    exact hCharge'
  have hCardLedger (u : Fin a) :
      Fintype.card (B u)+Fintype.card (Q u)+Fintype.card (T u)=M u := by
    rw [hB,hQ,hT]
    exact (hDims.1 u).2.2.2.2
  have hCapacity := (x2_original_extra_roster_capacity0615 ha g p i j hgp hig hip hjg hjp hij.symm
    hCardLedger δ σ).2 (by simpa only [hB,hQ,hT] using h75)
  change δ≤roster.card+free.card at hCapacity
  have hEnough' : Fintype.card S*Fintype.card J-h0≤roster.card+free.card := by
    rw [hS]
    omega
  let Phys := fun (Ui Ug : Submodule ℂ (Fin b→ℂ)) (P : (Fin b→ℂ)→ₗ[ℂ](IZ→ℂ)) =>
    MarkedShortPhysical0450 (J:=J) (d i) (r i) (d j) (r j) (o i)
      (M (idx 2)) (M (idx 4)) Ui Ug P (SL i) (SL j) (SL i (.inr (.inr starI))) 0 starJ
  have hReady : ∃ (Ui Ug : Submodule ℂ (Fin b→ℂ)) (P : (Fin b→ℂ)→ₗ[ℂ](IZ→ℂ))
      (phys : Phys Ui Ug P) (t : Fin 5),
      finrank ℂ Ui=M i ∧ finrank ℂ Ug=M g ∧ P.ker=Ug ∧ idx 5=idx t.castSucc ∧
      (![phys.Jj.range,Ui,phys.Next,Ug,phys.Out] : Fin 5→Submodule ℂ (Fin b→ℂ)) t⊔Ug=⊤ ∧
      Disjoint (Ug⊓phys.Out) (Ug⊓(![phys.Jj.range,Ui,phys.Next,Ug,phys.Out] : Fin 5→Submodule ℂ (Fin b→ℂ)) t) := by
    rcases hCollision with hc|hc|hc
    · obtain ⟨Ui,Ug,P,hUi,hUg,hPU,⟨phys⟩⟩ := x2_marked_short_original_input0534 ha G i j g hGi hijN hjO
        starI starJ y hD hK hOut hBasic hMass hB hQ hT hIZ hShort
      have phys' : Phys Ui Ug P := by
        dsimp [Phys]
        have hni : next i=idx 2 := hiN
        have hoi : out i=idx 4 := hiO
        rw [←hni,←hoi]; exact phys
      have hUiDim : finrank ℂ Ui=finrank ℂ (F i→ℂ) := by
        rw [hUi,Module.finrank_fintype_fun_eq_card,hSites]
      have hBud : o i+(finrank ℂ Ug+Fintype.card (F j)-finrank ℂ (Fin b→ℂ))≤finrank ℂ Ui := by
        rw [hUi,hUg,hSites j,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
        have hDo := hOut g
        change M (idx 3)+M (finRotate a (idx 3))-b < b-M ((G.trans (finRotate a)) (idx 3)) at hDo
        rw [hgN,hgO,hc] at hDo
        change M g+M (idx 4)-b < b-M j at hDo
        have h3 := hPair g (idx 4)
        have h1 := hPair i (idx 4)
        have h2 := hPair g j
        change M i+M (out i)-b+(M g+M j-b)≤M i
        rw [hiO]
        exact collision_budget1225 b (M i) (M g) (M (idx 4)) (M j) h1 h3 h2 hDo
      obtain ⟨pn,_,_,_,_,_,_,_,_,hSep⟩ := x2_marked_collision_j_record1059
        (d i) (r i) (d j) (r j) (o i) (M (idx 2)) (M (idx 4)) Ui Ug P
        (SL i) (SL j) (SL i (.inr (.inr starI))) 0 starJ phys' hPU hUiDim hBud
      exact ⟨Ui,Ug,P,pn,0,hUi,hUg,hPU,hc,pn.hJjUg,hSep⟩
    · obtain ⟨Ui,Ug,P,hUi,hUg,hPU,hTop,phys,hSep⟩ := x2_marked_collision_i_original_input1140 ha G i j g hGi hijN hjO
        starI starJ y hD hK hOut hBasic hMass hB hQ hT hIZ hShort
      have hh : ∃ rec : MarkedShortPhysical0450 (J:=J) (d i) (r i) (d j) (r j) (o i)
          (M (next i)) (M (out i)) Ui Ug P (SL i) (SL j) (SL i (.inr (.inr starI))) 0 starJ,
          Disjoint (Ug⊓rec.Out) (Ug⊓Ui) := ⟨phys,hSep⟩
      have hn' : next i=idx 2 := hiN
      have ho' : out i=idx 4 := hiO
      rw [hn',ho'] at hh
      obtain ⟨phys',hSep'⟩ := hh
      exact ⟨Ui,Ug,P,phys',1,hUi,hUg,hPU,hc,hTop,hSep'⟩
    · obtain ⟨Ui,Ug,P,hUi,hUg,hPU,⟨phys⟩⟩ := x2_marked_short_original_input0534 ha G i j g hGi hijN hjO
        starI starJ y hD hK hOut hBasic hMass hB hQ hT hIZ hShort
      have phys' : Phys Ui Ug P := by
        dsimp [Phys]
        have hni : next i=idx 2 := hiN
        have hoi : out i=idx 4 := hiO
        rw [←hni,←hoi]; exact phys
      have hUiDim : finrank ℂ Ui=finrank ℂ (F i→ℂ) := by
        rw [hUi,Module.finrank_fintype_fun_eq_card,hSites]
      have hGap : finrank ℂ Ui≤finrank ℂ Ug+1 := by
        rw [hUi,hUg]
        have h1 := balanced_owner_bounds100 ha (R:=R) i
        have h2 := balanced_owner_bounds100 ha (R:=R) g
        omega
      have hsl : Function.Injective (SL i) := by
        intro l l' hl
        have he : (Fintype.equivFin (F i) l).val+1=(Fintype.equivFin (F i) l').val+1 :=
          Nat.cast_injective hl
        exact (Fintype.equivFin (F i)).injective (Fin.ext (Nat.add_right_cancel he))
      have hBpos : Nonempty (B i) := Fintype.card_pos_iff.mp (by rw [hB]; have := hBasic i; omega)
      have hDpos : 0<d i := by have :=hD i; omega
      have hBud : o i+(finrank ℂ Ug+M (idx 2)-finrank ℂ (Fin b→ℂ))≤finrank ℂ Ui := by
        rw [hUi,hUg,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
        have hDo := hOut g
        change M (idx 3)+M (finRotate a (idx 3))-b < b-M ((G.trans (finRotate a)) (idx 3)) at hDo
        rw [hgN,hgO,hc] at hDo
        change M g+M (idx 4)-b < b-M (idx 2) at hDo
        have h3 := hPair g (idx 4)
        have h1 := hPair i (idx 4)
        have h2 := hPair g (idx 2)
        change M i+M (out i)-b+(M g+M (idx 2)-b)≤M i
        rw [hiO]
        exact collision_budget1225 b (M i) (M g) (M (idx 4)) (M (idx 2)) h1 h3 h2 hDo
      obtain ⟨pn,_,_,_,_,_,_,_,hTop,hSep⟩ := x2_marked_collision_next_record1140
        (d i) (r i) (d j) (r j) (o i) (M (idx 2)) (M (idx 4)) Ui Ug P
        (SL i) (SL j) (SL i (.inr (.inr starI))) 0 starJ phys' hPU hUiDim hGap hsl hDpos (hR i) hBpos hBud
      exact ⟨Ui,Ug,P,pn,2,hUi,hUg,hPU,hc,hTop,hSep⟩
  obtain ⟨Ui,Ug,P,phys',t,hUi,hUg,hPU,hcol,hGO,hSep⟩ := hReady
  have hGtG : d g<Fintype.card (B g) := by rw [hB]; have :=hK g; have :=hBasic g; omega
  exact x2_actual_marked_collision_short_full_exit_allg1225 ha G idx hFirst t hcol hijN hjO hiN hiO hgN hgO p hp hgp hip hjp
    hD hOut d r (o i) (hR i) (hR j) (hR g)
    starI starJ star hsI hsJ (hRnone g) Ui Ug P hPU (hSites j) hUi hUg phys'
    hn ho hno (fun u=>(hSites u).symm) hGO hSep e eZ hNone' hA hO hDcap hBcap hGtG hOCi hOCj hOrd
    hEx' hCharge'' hEnough'
#print axioms x2_actual_marked_collision_short_full_original_allg1225
end RectangularH3.X2
