import X2ActualFullOwnerRankGeneric0615
import X2MixedNativeSourceOpen0338
import X2MixedChartOutKernel0450
import X2MixedChartPhysicalKernel0338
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

/-- Simultaneous actual outgoing kernels at the original common parameter
point, for all owners and not just a chosen receiver. The ambient and
source determinant factors are intersected on the same Raw. -/
theorem x2_actual_all_owner_out_generic0711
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
      (∀u v,u≠v→(cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range ⊔
        (cotypeOwnerEval1352 (t ∘ Sum.inl) v).mulVecLin.range=⊤) ∧
      (∀u,(x2MixedOwnerSource0338 (fun j=>t (.inr ⟨u,j⟩)) (star u) (e u)).det≠0) ∧
      (∀u,(nativeFullY0203 ((Rec t).donor u)).range = (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range) ∧
      NativeKernelCondition0203 (Rec t) (fun u=>cotypeNeighborQuot1702 (t ∘ Sum.inl) (next u)) ∧
      ∀u,((cotypeNeighborQuot1702 (t ∘ Sum.inl) (out u)).comp
        (nativeFullY0203 ((Rec t).donor u))).ker =
          span ℂ (Set.range fun j : WP u⊕OC u =>
            (x2MixedOwnerSource0338 (fun l=>t (.inr ⟨u,l⟩)) (star u) (e u)).col
              ((e u).symm (.inr (.inl j))))) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro next out V₁ V₂ Slots Raw O N D NB OB MB Rec
  have hMain := x2_actual_full_owner_rank_generic0615 (WC:=WC) (J₀:=J₀)
    ha G hn ho hno hD hDout star hNone e hA hO hM hDcap hBcap
  have hSource : Generic (fun t : Raw→ℂ=>∀u,
      (x2MixedOwnerSource0338 (fun j=>t (.inr ⟨u,j⟩)) (star u) (e u)).det≠0) := by
    apply x2_mixed_native_source_open0338
    intro u
    obtain ⟨t,_,hS⟩:=x2_mixed_actual_local_seed0338 (WC:=WC) (J₀:=J₀) ha G u (hn u) (ho u) (hno u)
      hD hDout star (hNone u) e (hA u) (hO u) (hM u) (hDcap u) (hBcap u)
    exact ⟨fun j=>t (.inr ⟨u,j⟩),hS⟩
  refine (hMain.and hSource).mono ?_
  intro t h
  refine ⟨h.1.1,h.1.2.1,h.1.2.2,h.2,?_,?_,?_⟩
  · intro u
    let x := t ∘ Sum.inl
    obtain ⟨hm,hU,hO',hN',_⟩ := x2_cotype_actual_banks1949 x u (out u) (next u)
      h.1.2.1 (h.1.2.2 u (out u) (ho u)) (h.1.2.2 u (next u) (hn u))
    change (NB x u).mulVecLin.range=(cotypeOwnerEval1352 x u).mulVecLin.range⊓
      (cotypeOwnerEval1352 x (next u)).mulVecLin.range at hN'
    change (OB x u).mulVecLin.range=(cotypeOwnerEval1352 x u).mulVecLin.range⊓
      (cotypeOwnerEval1352 x (out u)).mulVecLin.range at hO'
    have hm' : (MB x u).mulVecLin.range=(cotypeOwnerEval1352 x u).mulVecLin.range := hm u
    have hU' : finrank ℂ (cotypeOwnerEval1352 x u).mulVecLin.range=M u := hU u
    have hrN : (NB x u).mulVecLin.range≤(MB x u).mulVecLin.range := by
      rw [hN',hm']
      exact inf_le_left
    have hrO : (OB x u).mulVecLin.range≤(MB x u).mulVecLin.range := by
      rw [hO',hm']
      exact inf_le_left
    have hR : (nativeFullY0203 ((Rec t).donor u)).range ≤ (MB x u).mulVecLin.range :=
      x2_mixed_owner_frame_range0338 (fun j=>t (.inr ⟨u,j⟩)) (star u) (e u)
        (NB x u) (OB x u) (MB x u) hrN hrO
    change (nativeFullY0203 ((Rec t).donor u)).range=(cotypeOwnerEval1352 x u).mulVecLin.range
    apply Submodule.eq_of_le_of_finrank_le (by rw [←hm'];exact hR)
    rw [LinearMap.finrank_range_of_inj (h.1.1 u),hU',Module.finrank_fintype_fun_eq_card,hM u]
  · exact x2_mixed_chart_physical_kernel0338 next out star e (fun u=>(hM u).symm) hA t
      h.1.2.1 (fun u=>h.1.2.2 u (next u) (hn u)) (fun u=>h.1.2.2 u (out u) (ho u))
      h.2 h.1.1
  · exact x2_mixed_chart_out_kernel0450 next out star e (fun u=>(hM u).symm) hO t
      h.1.2.1 (fun u=>h.1.2.2 u (next u) (hn u)) (fun u=>h.1.2.2 u (out u) (ho u))
      h.2 h.1.1
#print axioms x2_actual_all_owner_out_generic0711
end RectangularH3.X2
