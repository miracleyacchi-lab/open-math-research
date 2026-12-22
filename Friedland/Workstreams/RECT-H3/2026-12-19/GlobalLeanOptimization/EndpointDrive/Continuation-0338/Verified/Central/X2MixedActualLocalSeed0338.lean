import X2OrdinaryMixedBlockOpen0258
import X2FixedReceiverTarget2113
import X2ActualNoneReceiverTarget0225
import X2PointedSourceExplicit0338
import X2MixedNativeOrbit0338
import X2OrdinaryBankWitness0338
import Mathlib.Data.Complex.Basic
namespace RectangularH3.X2
open Matrix MvPolynomial LinearMap Module Submodule RectangularH3.EarlyTransport46
variable {a b R : ℕ} {J₀ : Type}
variable {B Q T W WP OC EC WC : Fin a→Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (OC u)] [∀u,Fintype (EC u)]
local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "Ω" => (Σ v : Fin a,Fin b × Fin (M v))
local notation "VB" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))


/-- All literal owner columns on the same mixed raw ring and its actual
source determinant from explicit bank and slot capacities. -/
theorem x2_mixed_actual_local_seed0338
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (u : Fin a)
    (hn : u≠finRotate a u) (ho : u≠(G.trans (finRotate a)) u)
    (hno : finRotate a u≠(G.trans (finRotate a)) u)
    (hD : ∀v,2≤M v+M (finRotate a v)-b)
    (hDout : ∀v,M v+M (finRotate a v)-b < b-M ((G.trans (finRotate a)) v))
    (star : ∀v,Option (Q v⊕T v)) (hNone : star u=none → IsEmpty (WP u))
    (e : ∀v,F v ≃ W v ⊕ (WP v⊕OC v) ⊕ EC v)
    (hA : Fintype.card (W u)=M u+M (finRotate a u)-b)
    (hO : Fintype.card (WP u⊕OC u)=M u+M ((G.trans (finRotate a)) u)-b)
    (hM : M u=Fintype.card (F u))
    (hDcap : Fintype.card (WP u)≤Fintype.card (W u))
    (hBcap : Fintype.card (W u)+Fintype.card (WP u)≤Fintype.card (B u)) :
    let next := finRotate a
    let out := G.trans next
    let V₁ v := VB (M v) (M (next v))
    let V₂ v := VB (M v) (M (out v))
    let Slots v := CotypeOwnerSlot1444 (B v) (Q v⊕T v) J₀ (W v) (WP v) (OC v) (EC v)
      (WC v) (V₁ v) (V₂ v) (Fin (M v))
    let Raw := Ω ⊕ (Σv,Slots v)
    let O (v : Fin a) := x2LiteralOwnerMatrix0225 (K:=ℂ) (m:=M) (b:=b) v
    let N v := cotypeUniversalIntersection1352 (O v) (O (next v))
    let D v := cotypeUniversalIntersection1352 (O v) (O (out v))
    let orig := x2CotypeMixedNativeOrigin2253 (WC:=WC) (J₀:=J₀) star e N D O
    let Y : Matrix (Fin b) (F u) (MvPolynomial Raw ℂ) := fun i l => orig (.y u l i)
    ∃ t : Raw→ℂ, Function.Injective (Y.map (eval t)).mulVecLin ∧
      (x2MixedOwnerSource0338 (fun j=>t (.inr ⟨u,j⟩)) (star u) (e u)).det≠0 := by

  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro next out V₁ V₂ Slots Raw O N D orig Y
  obtain ⟨x,hDim,hN,hO',hDis⟩ := x2_ordinary_bank_witness0338 (K:=ℂ) ha G u hn ho hno hD hDout
  have hdA : Fintype.card (W u) =
      finrank ℂ ((O u).map (eval x)).mulVecLin.range +
      finrank ℂ ((O (next u)).map (eval x)).mulVecLin.range-finrank ℂ (Fin b→ℂ) := by
    rw [hDim,hDim,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    exact hA
  have hdO : Fintype.card (WP u⊕OC u) =
      finrank ℂ ((O u).map (eval x)).mulVecLin.range +
      finrank ℂ ((O (out u)).map (eval x)).mulVecLin.range-finrank ℂ (Fin b→ℂ) := by
    rw [hDim,hDim,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    exact hO
  have hdM : finrank ℂ ((O u).map (eval x)).mulVecLin.range=Fintype.card (F u) := by
    rw [hDim]
    exact hM
  obtain ⟨v,hv,hd⟩ : ∃ v : Slots u→ℂ,
      Function.Injective (cotypeMixedOwnerFrame2253 v (star u) (e u)
        ((N u).map (eval x)) ((D u).map (eval x)) ((O u).map (eval x))).mulVecLin ∧
      (x2MixedOwnerSource0338 v (star u) (e u)).det≠0 := by
    cases hs : star u with
    | none =>
      let _ : IsEmpty (WP u) := hNone hs
      obtain ⟨t,ht,_,hdt,_,_,_,_⟩ := x2_actual_none_receiver_target0225 (H:=WC u) (J:=J₀)
        (fun _=>0) (fun _=>0) (fun _=>0) 0 (e u) (by omega) (O u) (O (next u)) (O (out u)) x hN hO' hDis hdA hdO hdM
      exact ⟨t,ht,hdt⟩
    | some q =>
      obtain ⟨f : WP u↪W u⟩ := Function.Embedding.nonempty_of_card_le hDcap
      have hBC : Fintype.card (W u⊕WP u)≤Fintype.card (B u) := by rwa [Fintype.card_sum]
      obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le hBC
      obtain ⟨seed,hSeed⟩ := x2_pointed_source_explicit0338 f p q (e u)
      obtain ⟨t,ht,_,hEq,_,_,_,_⟩ := x2_fixed_receiver_target2113 (J:=J₀) (WC:=WC u) seed q (e u)
        (O u) (O (next u)) (O (out u)) x hSeed hN hO' hDis hdA hdO hdM
      refine ⟨t,ht,?_⟩
      change (cotypeOwnerSource1444 t q (e u)).det≠0
      rw [hEq]
      exact hSeed
  let vals (j : Fin a) : Slots j→ℂ := fun l=>if h:j=u then v (h ▸ l) else 0
  let t : Raw→ℂ := Sum.elim x (fun q=>vals q.1 q.2)
  let C := cotypeMixedOwnerFrame2253 v (star u) (e u) ((N u).map (eval x))
      ((D u).map (eval x)) ((O u).map (eval x))
  have hval : vals u=v := by funext l; simp [vals]
  have hY : Y.map (eval t)=C := by
    ext i l
    change eval t (orig (.y u l i))=_
    rw [congrFun (x2_cotype_mixed_native_origin_read2253 star e N D O t) _]
    change cotypeMixedOwnerFrame2253 (vals u) (star u) (e u)
      ((N u).map (eval x)) ((D u).map (eval x)) ((O u).map (eval x)) i l = _
    rw [hval]
  refine ⟨t,?_ ,?_⟩
  · rw [hY]
    exact hv
  · change (x2MixedOwnerSource0338 (vals u) (star u) (e u)).det≠0
    rw [hval]
    exact hd
#print axioms x2_mixed_actual_local_seed0338
end RectangularH3.X2
