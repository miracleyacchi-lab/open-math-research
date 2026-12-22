import X2MixedActualLocalSeed0338
import X2MixedNativeYOpen0338
import X2CotypeCommonPhysical1352
namespace RectangularH3.X2
open Matrix MvPolynomial LinearMap Module Submodule RectangularH3.EarlyTransport46 RectangularH3.Contact
variable {a b R : ℕ} {J₀ : Type}
variable {B Q T W WP OC EC WC : Fin a→Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (OC u)] [∀u,Fintype (EC u)]
local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "Ω" => (Σ v : Fin a,Fin b × Fin (M v))
local notation "VB" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

/-- Genuine Generic full-owner Y injection AND actual all-pair
ambient rank on the same original raw; independent of which receiver
has which Hall branch. This open is used to choose extra directions
from the full quotient, not from the possibly deficient basic image. -/
theorem x2_actual_full_owner_rank_generic0615
    (ha : 0<a) (G : Equiv.Perm (Fin a))
    (hn : ∀u,u≠finRotate a u) (ho : ∀u,u≠(G.trans (finRotate a)) u)
    (hno : ∀u,finRotate a u≠(G.trans (finRotate a)) u)
    (hD : ∀v,2≤M v+M (finRotate a v)-b)
    (hDout : ∀v,M v+M (finRotate a v)-b < b-M ((G.trans (finRotate a)) v))
    (star : ∀v,Option (Q v⊕T v)) (hNone : ∀u,star u=none→IsEmpty (WP u))
    (e : ∀v,F v ≃ W v ⊕ (WP v⊕OC v) ⊕ EC v)
    (hA : ∀u,Fintype.card (W u)=M u+M (finRotate a u)-b)
    (hO : ∀u,Fintype.card (WP u⊕OC u)=M u+M ((G.trans (finRotate a)) u)-b)
    (hM : ∀u,M u=Fintype.card (F u))
    (hDcap : ∀u,Fintype.card (WP u)≤Fintype.card (W u))
    (hBcap : ∀u,Fintype.card (W u)+Fintype.card (WP u)≤Fintype.card (B u))
 :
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
    let NB := fun (x : Ω → ℂ) v => (N v).map (eval x)
    let OB := fun (x : Ω → ℂ) v => (D v).map (eval x)
    let MB := fun (x : Ω → ℂ) v => (O v).map (eval x)
    let Rec := fun t : Raw→ℂ => decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)

    Generic (fun t : Raw→ℂ =>
      (∀u,Function.Injective (nativeFullY0203 ((Rec t).donor u))) ∧
      (∀u,Function.Injective (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVec) ∧
      ∀u v,u≠v→(cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range ⊔
        (cotypeOwnerEval1352 (t ∘ Sum.inl) v).mulVecLin.range=⊤) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro next out V₁ V₂ Slots Raw O N D NB OB MB Rec
  obtain ⟨hm,hPair,hTri⟩ := x2_paper_floor_cotype2159 ha G hD hDout
  have hLoc (u : Fin a) : ∃ t : Raw→ℂ,Function.Injective (nativeFullY0203 ((Rec t).donor u)) ∧
      (x2MixedOwnerSource0338 (fun j=>t (.inr ⟨u,j⟩)) (star u) (e u)).det≠0 := by
    obtain ⟨t,hY,hS⟩ := x2_mixed_actual_local_seed0338 ha G u (hn u) (ho u) (hno u)
      hD hDout star (hNone u) e (hA u) (hO u) (hM u) (hDcap u) (hBcap u)
    refine ⟨t,?_,hS⟩
    let orig := x2CotypeMixedNativeOrigin2253 (WC:=WC) (J₀:=J₀) star e N D O
    have he : (Matrix.of (fun i l => orig (.y u l i))).map (eval t) =
        Matrix.of (fun i l=>((Rec t).donor u).y l i) := by
      ext i l
      change eval t (orig (.y u l i))=_
      exact congrFun (x2_cotype_mixed_native_origin_read2253 star e N D O t) (.y u l i)
    change Function.Injective (Matrix.of (fun i l=>((Rec t).donor u).y l i)).mulVec
    rw [←he]
    exact hY
  have hNY := x2_mixed_native_y_open0338 star e N D O
    (fun u => ⟨(hLoc u).choose,(hLoc u).choose_spec.1⟩)
  let U (x : Ω → ℂ) (u : Fin a) := (cotypeOwnerEval1352 x u).mulVecLin.range
  let H (x : Ω → ℂ) :=
    (∀ u,Function.Injective (cotypeOwnerEval1352 x u).mulVec) ∧
    (∀ u v,u≠v → U x u ⊔ U x v = ⊤) ∧
    (∀ u,Disjoint (U x u⊓U x (next u)) (U x u⊓U x (out u)))
  have hC : Generic H := x2_cotype_common_physical1352 next out hm (fun u v _=>hPair u v) hn ho hno hTri
  have hLift : Generic (fun t : Raw → ℂ => H (t ∘ Sum.inl)) := by
    obtain ⟨f,hf,hfH⟩ := hC
    refine ⟨rename Sum.inl f,?_ ,fun t ht => hfH (t ∘ Sum.inl) ?_⟩
    · intro hz
      apply hf
      apply (rename_injective Sum.inl Sum.inl_injective (R:=ℂ))
      rwa [map_zero]
    · rwa [MvPolynomial.eval_rename] at ht
  exact (hNY.and hLift).mono (fun _ h=>⟨h.1,h.2.1,h.2.2.1⟩)
#print axioms x2_actual_full_owner_rank_generic0615
end RectangularH3.X2
