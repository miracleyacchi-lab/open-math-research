import X2OrdinaryMixedBlockOpen0258
import X2FixedReceiverTarget2113
import X2OrdinaryBankWitness0338
import Mathlib.Data.Complex.Basic
namespace RectangularH3.X2
open Matrix MvPolynomial LinearMap Module Submodule RectangularH3.EarlyTransport46
variable {a b R : ℕ} {J₀ S : Type} [Fintype S]
variable {B Q T W WP OC EC WC : Fin a→Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (OC u)] [∀u,Fintype (EC u)]
local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "Ω" => (Σ v : Fin a,Fin b × Fin (M v))
local notation "VB" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

/-- Literal independent selected B_u columns of the same mixed raw ring,
in the ordinary pointed case, from one actual retained source determinant. No prechosen abstract hY input. -/
theorem x2_ordinary_pointed_selected_witness0338
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (u : Fin a)
    (hn : u≠finRotate a u) (ho : u≠(G.trans (finRotate a)) u)
    (hno : finRotate a u≠(G.trans (finRotate a)) u)
    (hD : ∀v,2≤M v+M (finRotate a v)-b)
    (hDout : ∀v,M v+M (finRotate a v)-b < b-M ((G.trans (finRotate a)) v))
    (star : ∀v,Option (Q v⊕T v)) (q : Q u⊕T u) (hSome : star u=some q)
    (e : ∀v,F v ≃ W v ⊕ (WP v⊕OC v) ⊕ EC v)
    (hA : Fintype.card (W u)=M u+M (finRotate a u)-b)
    (hO : Fintype.card (WP u⊕OC u)=M u+M ((G.trans (finRotate a)) u)-b)
    (hM : M u=Fintype.card (F u)) (pick : S↪B u) :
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
    let Y : Matrix (Fin b) S (MvPolynomial Raw ℂ) := fun i l => orig (.y u (.inl (pick l)) i)
    (∃ seed : Slots u→ℂ, (cotypeOwnerSource1444 seed q (e u)).det≠0) →
    ∃ t : Raw→ℂ, Function.Injective (Y.map (eval t)).mulVecLin := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro next out V₁ V₂ Slots Raw O N D orig Y hSeed
  obtain ⟨seed,hSeed⟩ := hSeed
  obtain ⟨x,hDim,hN,hO',hDis⟩ := x2_ordinary_bank_witness0338 (K:=ℂ) ha G u hn ho hno hD hDout
  obtain ⟨v,hv,_,_,_,_,_,_⟩ := x2_fixed_receiver_target2113 seed q (e u) (O u) (O (next u)) (O (out u)) x hSeed
    hN hO' hDis
    (by rw [hDim,hDim,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]; exact hA)
    (by rw [hDim,hDim,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]; exact hO)
    (by rw [hDim]; exact hM)
  let vals (j : Fin a) : Slots j→ℂ := fun l=>if h:j=u then v (h ▸ l) else 0
  let t : Raw→ℂ := Sum.elim x (fun q=>vals q.1 q.2)
  let C := cotypeOwnerFrame1444 v q (e u) ((N u).map (eval x))
    ((D u).map (eval x)) ((O u).map (eval x))
  have hY : Y.map (eval t)=C.submatrix _root_.id (Sum.inl ∘ pick) := by
    ext i l
    change eval t (orig (.y u (.inl (pick l)) i))=_
    rw [congrFun (x2_cotype_mixed_native_origin_read2253 star e N D O t) _]
    change cotypeMixedOwnerFrame2253 (vals u) (star u) (e u) ((N u).map (eval x))
      ((D u).map (eval x)) ((O u).map (eval x)) i (.inl (pick l)) = _
    have hval : vals u=v := by funext l; simp [vals]
    rw [hval,hSome]
    rfl
  refine ⟨t,?_⟩
  rw [hY]
  exact Matrix.mulVec_injective_iff.mpr ((Matrix.mulVec_injective_iff.mp hv).comp _
    (Sum.inl_injective.comp pick.injective))
#print axioms x2_ordinary_pointed_selected_witness0338
end RectangularH3.X2
