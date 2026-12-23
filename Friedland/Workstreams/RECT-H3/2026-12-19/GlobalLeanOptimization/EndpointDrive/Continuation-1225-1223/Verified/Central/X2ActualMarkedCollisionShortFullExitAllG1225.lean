import X2ActualMarkedShortFullExit0615
import X2ActualMarkedCollisionH0ExceptionalAllG1225

namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1 RectangularH3.Contact
open RectangularH3.EarlyTransport46
open scoped BigOperators

variable {a b R : ℕ} {B Q T OC EC : Fin a → Type} {IZ J₀ J : Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (OC u)] [∀u,Fintype (EC u)]
  [Fintype IZ] [Fintype J₀] [DecidableEq J₀] [Fintype J] [DecidableEq J]

local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "SL" => x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)
local notation "CR" => (Σ u : Fin a,Fin b × Fin (M u))
local notation "CN" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

omit [DecidableEq J] in
/-- The basic roster is literally filtered by the original g,p,i owner exclusions.
This retains the original label set without importing redundant old 77 implementations. -/
theorem x2_actual_marked_collision_short_full_exit_allg1225
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (idx : Fin 6→Fin a)
    (hFirst : Function.Injective (idx ∘ Fin.castSucc : Fin 5→Fin a)) (t : Fin 5) (hCollision : idx 5=idx t.castSucc)
    (hijN : finRotate a (idx 0)=idx 1) (hjO : (G.trans (finRotate a)) (idx 0)=idx 3)
    (hiN : finRotate a (idx 1)=idx 2) (hiO : (G.trans (finRotate a)) (idx 1)=idx 4)
    (hgN : finRotate a (idx 3)=idx 4) (hgO : (G.trans (finRotate a)) (idx 3)=idx 5)
    (p : Fin a) (hp : finRotate a p=idx 3) (hgp : idx 3≠p) (hip : idx 1≠p) (hjp : idx 0≠p)
    (hD : ∀u,2≤M u+M (finRotate a u)-b)
    (hDout : ∀u,M u+M (finRotate a u)-b < b-M ((G.trans (finRotate a)) u))
    (d r : Fin a→ℕ) (m : ℕ) (hr : r (idx 1)≤d (idx 1))
    (hrj : r (idx 0)≤d (idx 0)) (hRg : r (idx 3)≤d (idx 3))
    [Subsingleton (T (idx 0))]
    (starI : T (idx 1)) (starJ : T (idx 0)) (star : ∀u,Option (Q u⊕T u))
    (hsI : star (idx 1)=some (.inr starI)) (hsJ : star (idx 0)=some (.inr starJ)) (hNoneG : star (idx 3)=none → r (idx 3)=d (idx 3))
    (Ui Ug : Submodule ℂ (Fin b→ℂ)) (P : (Fin b→ℂ)→ₗ[ℂ](IZ→ℂ))
    (hPU : P.ker=Ug)
    (hjCard : Fintype.card (F (idx 0))=M (idx 0))
    (hDi : finrank ℂ Ui=M (idx 1)) (hDg : finrank ℂ Ug=M (idx 3))
    (phys : MarkedShortPhysical0450 (J:=J) (d (idx 1)) (r (idx 1)) (d (idx 0)) (r (idx 0))
      m (M (idx 2)) (M (idx 4)) Ui Ug P (SL (idx 1)) (SL (idx 0))
      (SL (idx 1) (.inr (.inr starI))) 0 starJ)
    (hn : ∀u,u≠finRotate a u) (ho : ∀u,u≠(G.trans (finRotate a)) u)
    (hno : ∀u,finRotate a u≠(G.trans (finRotate a)) u)
    (hM : ∀u,M u=Fintype.card (F u))
    (hGO : (![phys.Jj.range,Ui,phys.Next,Ug,phys.Out] : Fin 5→Submodule ℂ (Fin b→ℂ)) t ⊔ Ug=⊤)
    (hSep : Disjoint (Ug⊓phys.Out) (Ug⊓(![phys.Jj.range,Ui,phys.Next,Ug,phys.Out] : Fin 5→Submodule ℂ (Fin b→ℂ)) t)) :
    let i := idx 1
    let j := idx 0
    let g := idx 3
    let W := fun u => Fin (d u-r u) ⊕ Fin (r u)
    let WP := fun u => Fin (d u-r u)
    let WC := fun u => Fin (r u)
    let next := finRotate a
    let out := G.trans next
    let V₁ := fun u => CN (M u) (M (next u))
    let V₂ := fun u => CN (M u) (M (out u))
    let V₃ := fun u => Fin (M u)
    let S := Fin (b-M g)
    let L := {u : Fin a // u≠g ∧ u≠p ∧ u≠i ∧ u≠j}
    let active := fun u : Fin a=>decide (u≠g ∧ u≠p ∧ u≠i ∧ u≠j)
    let roster := (Finset.univ : Finset (rawBasic0134 (B:=B))).filter (fun l=>l.1≠g ∧ l.1≠p ∧ l.1≠i)
    let sr := roster.filter (fun l=>l.1=j)
    let free := (Finset.univ : Finset (Σu,Q u⊕T u)).filter (fun l=>l.1≠g ∧ l.1≠p ∧ l.1≠j ∧
      (l.1≠i ∨ l.2.isLeft))
    let h0 := Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j)
    ∀ (e : ∀u,F u ≃ W u⊕(WP u⊕OC u)⊕EC u) (eZ : J₀ ≃ (F g⊕F p)⊕J),
    (∀u,star u=none→IsEmpty (WP u)) →
    (∀u,Fintype.card (W u)=M u+M (next u)-b) →
    (∀u,Fintype.card (WP u⊕OC u)=M u+M (out u)-b) →
    (∀u,Fintype.card (WP u)≤Fintype.card (W u)) →
    (∀u,Fintype.card (W u)+Fintype.card (WP u)≤Fintype.card (B u)) →
    d g<Fintype.card (B g) →
    Fintype.card (WP i)+Fintype.card (OC i)=m →
    Fintype.card (WP j)+Fintype.card (OC j)+Fintype.card IZ=Fintype.card (F j) →
    (∀ u : L,Fintype.card S≤Fintype.card (B u.1)) →
    h0+sr.card ≤ min (finrank ℂ (IZ→ℂ)) (Fintype.card (B j)-(d j-r j))*Fintype.card J →
    (∑ u : Fin a,if active u then Fintype.card S else ownerCounts0113 Sigma.fst roster u)≤
      Fintype.card S * Fintype.card J-h0 →
    Fintype.card S * Fintype.card J-h0≤roster.card+free.card →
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
  intro i j g W WP WC next out V₁ V₂ V₃ S L active roster sr free h0 e eZ hNone hA hO hDcap hBcap hGtG hOCi hOCj hK hExBudget hBudget hEnough O NN OO NB OB MB SZ Raw Rec
  have hMem (l : rawBasic0134 (B:=B)) : l∈roster ↔ l.1≠g ∧ l.1≠p ∧ l.1≠i := by simp [roster]
  have hDg' : finrank ℂ (F g→ℂ)=finrank ℂ Ug := by rw [Module.finrank_fintype_fun_eq_card,←hM g,hDg]
  let J₀r := LinearEquiv.ofFinrankEq (F g→ℂ) Ug hDg'
  let Jref := Ug.subtype.comp J₀r.toLinearMap
  have hJrefI : Function.Injective Jref := Subtype.val_injective.comp J₀r.injective
  have hJrefRange : Jref.range=Ug := by
    ext v
    constructor
    · rintro ⟨u,hu⟩
      exact hu ▸ (J₀r u).property
    · intro hv
      refine ⟨J₀r.symm ⟨v,hv⟩,?_⟩
      change (J₀r (J₀r.symm ⟨v,hv⟩)).val=v
      rw [LinearEquiv.apply_symm_apply]
  obtain ⟨SY,hTop,hGuard⟩ := x2_mixed_actual_full_guard0411 ha G hn ho hno hD hDout star hNone e hA hO hM hDcap hBcap
    g p hgp SZ (fun _ : Unit=>Jref) (fun _=>hJrefI)
  obtain ⟨hm,_,_⟩ := x2_paper_floor_cotype2159 ha G hD hDout
  have hBasicG : 2*d g-r g≤Fintype.card (B g) := by
    have hh := hBcap g
    simp only [W,WP,Fintype.card_sum,Fintype.card_fin] at hh
    omega
  obtain ⟨t,hCore,hAug⟩ := x2_actual_marked_collision_h0_exceptional_allg1225 ha G idx hFirst t hCollision hijN hjO hiN hiO hgN hgO p hp hgp hip hjp
    hD hDout d r m hr hrj hRg starI starJ star hsI hsJ hNoneG Ui Ug P hPU hjCard hDi hDg phys hM hGO hSep
    e eZ SY Jref hJrefRange (hTop ()) hA hO hBasicG hGtG hOCi hOCj hExBudget
  have hG := hGuard.mono (fun _ h=>h.1)
  let Urow (t : Raw→ℂ) u := (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range
  have hAmb : Generic (fun t : Raw→ℂ =>
      (∀u,Function.Injective (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVec) ∧
      (∀u,Urow t u⊔Urow t (next u)=⊤) ∧
      (∀u,Urow t u⊔Urow t (out u)=⊤) ∧
      (∀u,Disjoint (Urow t u⊓Urow t (next u)) (Urow t u⊓Urow t (out u)))) :=
    hGuard.mono (fun t h=>⟨h.2.1,(fun u=>h.2.2.1 u _ (hn u)),(fun u=>h.2.2.1 u _ (ho u)),h.2.2.2⟩)
  let owner : L→Fin a := Subtype.val
  let pick : ∀l : L,S↪B (owner l) := fun l=>Classical.choice (Function.Embedding.nonempty_of_card_le (hK l))
  let ρ : Fin b≃Fin (M g)⊕S := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin,S]; have :=hm g;omega)
  let orig := x2CotypeMixedNativeOrigin2253 (WC:=WC) (J₀:=J₀) star e NN OO O
  let Y (l : L) : Matrix (Fin b) S (MvPolynomial Raw ℂ) :=
    fun row h=>orig (.y (owner l) (.inl (pick l h)) row)
  let U : Matrix (Fin b) (Fin (M g)) (MvPolynomial Raw ℂ) := (O g).map (rename Sum.inl)
  have hOrd (l : L) : Generic (fun t : Raw→ℂ=>eval t (((Matrix.fromCols U (Y l)).submatrix ρ.symm _root_.id).det)≠0) := by
    let u := owner l
    have hgn : next u≠g := by
      intro hh
      exact l.2.2.1 (next.injective (hh.trans hp.symm))
    have hgo : out u≠g := by
      intro hh
      exact l.2.2.2.2 (out.injective (hh.trans hjO.symm))
    cases hs : star u with
    | none =>
      let _ : IsEmpty (WP u) := hNone u hs
      exact x2_ordinary_none_block_generic0338 ha G g u l.2.1 hgn hgo (hn u) (ho u)
        (hno u) hD hDout star hs e (by have :=hBcap u;omega) (hA u) (hO u) (hM u) (pick l) ρ
    | some q =>
      obtain ⟨f : WP u↪W u⟩ := Function.Embedding.nonempty_of_card_le (hDcap u)
      have hBC : Fintype.card (W u⊕WP u)≤Fintype.card (B u) := by rw [Fintype.card_sum]; exact hBcap u
      obtain ⟨basis⟩ := Function.Embedding.nonempty_of_card_le hBC
      exact x2_ordinary_pointed_block_generic0338 ha G g u l.2.1 hgn hgo (hn u) (ho u)
        (hno u) hD hDout star q hs e f basis (hA u) (hO u) (hM u) (pick l) ρ
  have hPick : ∀l h,(⟨owner l,pick l h⟩ : rawBasic0134 (B:=B))∈roster := fun l h=>
    (hMem _).mpr ⟨l.2.1,l.2.2.1,l.2.2.2.1⟩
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
    have hG : u≠g := hlu ▸ he.1
    have hP : u≠p := hlu ▸ he.2.1
    have hI : u≠i := hlu ▸ he.2.2
    have hTrue : active u=true := decide_eq_true ⟨hG,hP,hI,hu⟩
    rw [hf] at hTrue
    exact Bool.false_ne_true hTrue
  have hFreeMem (l : Σu,Q u⊕T u) : l∈free ↔ l.1≠g ∧ l.1≠p ∧ l.1≠j ∧
      l.2.elim (fun _=>True) (fun _=>l.1≠i) := by
    rcases l with ⟨u,l⟩
    cases l <;> simp [free]
  have hFull : Generic (fun t : Raw→ℂ=>
      (∀u,Function.Injective (nativeFullY0203 ((Rec t).donor u))) ∧
      (∀u,u≠g→Urow t u⊔Urow t g=⊤)) :=
    (x2_actual_full_owner_rank_generic0615 (WC:=WC) (J₀:=J₀) ha G hn ho hno hD hDout star hNone e hA hO hM hDcap hBcap).mono
      (fun _ h=>⟨h.1,fun u hu=>h.2.2 u g hu⟩)
  obtain ⟨t₁,hp₁,s,hs,hS,hOnto,hNeed⟩ :=
    x2_mixed_maximal_basic_carry_inputs0615 next out star e (fun u=>(hM u).symm) g p i j SY SZ roster owner pick ρ
      hPick active hActive hExcluded
      (fun l hl=>((hMem l).mp hl).1)
      (fun l hl=>((hMem l).mp hl).2.1)
      (fun l hl=>((hMem l).mp hl).2.2)
      free (fun l hl=>((hFreeMem l).mp hl).1)
      hG hAmb ⟨t,hCore.ge⟩ ⟨t,hAug⟩ hOrd hBudget hFull hEnough
  obtain ⟨se,hse,t₂,_,hp₂,_,_,hSpan⟩ := x2_native_residual_carry0615 star e NB OB MB t₁ g p i j SY SZ s free
    (fun l hl=>((hFreeMem l).mp hl).1) (fun l hl=>((hFreeMem l).mp hl).2.1)
    (fun l hl=>((hFreeMem l).mp hl).2.2.1)
    (fun q hq=>((hFreeMem _).mp hq).2.2.2 rfl)
    hp₁ hS hOnto hNeed
  exact ⟨SY,t₂,hp₂,s,hs,se,hse,hSpan⟩
#print axioms x2_actual_marked_collision_short_full_exit_allg1225
end RectangularH3.X2
