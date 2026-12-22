import X2OrdinaryPointedSelectedWitness0338
import X2PointedSourceExplicit0338
namespace RectangularH3.X2
open Matrix MvPolynomial LinearMap Module Submodule RectangularH3.EarlyTransport46 RectangularH3.Contact
variable {a b R : ℕ} {J₀ S : Type} [Fintype S] [DecidableEq S]
variable {B Q T W WP OC EC WC : Fin a→Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (OC u)] [∀u,Fintype (EC u)]
local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "Ω" => (Σ v : Fin a,Fin b × Fin (M v))
local notation "VB" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

theorem x2_ordinary_pointed_block_generic0338
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (g u : Fin a)
    (hgu : u≠g) (hgn : finRotate a u≠g) (hgo : (G.trans (finRotate a)) u≠g)
    (hn : u≠finRotate a u) (ho : u≠(G.trans (finRotate a)) u)
    (hno : finRotate a u≠(G.trans (finRotate a)) u)
    (hD : ∀v,2≤M v+M (finRotate a v)-b)
    (hDout : ∀v,M v+M (finRotate a v)-b < b-M ((G.trans (finRotate a)) v))
    (star : ∀v,Option (Q v⊕T v)) (sta : Q u⊕T u) (hSome : star u=some sta)
    (e : ∀v,F v ≃ W v ⊕ (WP v⊕OC v) ⊕ EC v)
    (q : WP u↪W u) (basis : (W u⊕WP u)↪B u)
    (hA : Fintype.card (W u)=M u+M (finRotate a u)-b)
    (hO : Fintype.card (WP u⊕OC u)=M u+M ((G.trans (finRotate a)) u)-b)
    (hM : M u=Fintype.card (F u)) (pick : S↪B u)
    (p : Fin b ≃ Fin (M g) ⊕ S) :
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
    let U : Matrix (Fin b) (Fin (M g)) (MvPolynomial Raw ℂ) := (O g).map (rename Sum.inl)
    Generic (fun t : Raw→ℂ => eval t (((Matrix.fromCols U Y).submatrix p.symm _root_.id).det)≠0) := by

  classical
  intro next out V₁ V₂ Slots Raw O N D orig Y U
  exact x2_ordinary_mixed_block_open0258 b M next out g u hgu hgn hgo star e pick p
    (x2_ordinary_pointed_selected_witness0338 ha G u hn ho hno hD hDout star sta hSome e hA hO hM pick
      (x2_pointed_source_explicit0338 q basis sta (e u)))

#print axioms x2_ordinary_pointed_block_generic0338
end RectangularH3.X2
