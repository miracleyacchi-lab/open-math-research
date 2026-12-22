import X2MixedPivotOpen0338
import X2NativeFixedFullRank0615
import X2CotypeMixedNativeOrigin2253
import X2CotypeRawOpen1352
import Mathlib.Algebra.MvPolynomial.Monad
namespace RectangularH3.X2
open MvPolynomial Matrix Module Submodule RectangularH3.X1 RectangularH3.Contact
variable {K G I₀ J₀ I J Ω : Type*} [Field K]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ : G→Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
  [∀u,Fintype (V₁ u)] [∀u,Fintype (V₂ u)] [∀u,Fintype (V₃ u)]
  [Fintype I₀] [Fintype J₀] [Fintype I] [Fintype J]
local notation "F" => Site0203 B Q T
local notation "Slots" => (fun u=>CotypeOwnerSlot1444 (B u) (Q u⊕T u) J₀
  (W u) (WP u) (OC u) (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u))
local notation "Raw" => (Ω⊕(Σ u,Slots u))

/-- The actual marked/ordinary receiver witness yields a true nonzero
rank minor on the common ORIGINAL raw space, not just on the space of
arbitrary independent native columns. The selected original label set
is fixed at the witness and retained when choosing the later common point. -/
theorem x2_mixed_fixed_full_generic0615
    (star : ∀u,Option (Q u⊕T u)) (e : ∀u,F u≃W u⊕(WP u⊕OC u)⊕EC u)
    (Next : ∀u,Matrix I₀ (V₁ u) (MvPolynomial Ω K))
    (Out : ∀u,Matrix I₀ (V₂ u) (MvPolynomial Ω K))
    (Own : ∀u,Matrix I₀ (V₃ u) (MvPolynomial Ω K))
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (roster : Finset (rawBasic0134 (B:=B))) (free : Finset (Σu,Q u⊕T u)) :
    let _orig := x2CotypeMixedNativeOrigin2253 (WC:=WC) (J₀:=J₀) star e Next Out Own
    let Read t := decodeNative0203 (x2CotypeMixedNativeChart2253 star e
      (fun x u=>(Next u).map (eval x)) (fun x u=>(Out u).map (eval x))
      (fun x u=>(Own u).map (eval x)) t)
    Generic (fun t : Raw→K=>NativePivotGuard0203 (Read t) g p SY SZ) →
    (∃ t : Raw→K, ∃ hp : NativePivotGuard0203 (Read t) g p SY SZ, ∃ s : Finset (rawBasic0134 (B:=B)),
      s⊆roster ∧ ∃ se : Finset (Σu,Q u⊕T u), se⊆free ∧ let R := normalizedPhysicalRow0203 (Read t) g p SY SZ hp
      span K (Set.range (nativeFixedBasicMat0534 R i j s).col) ⊔
        span K (Set.range (fun l:se=>ordinary0134 (R.donor l.val.1) (.inr l.val.2)))=⊤) →
    ∃ s : Finset (rawBasic0134 (B:=B)),s⊆roster ∧
      ∃ se : Finset (Σu,Q u⊕T u),se⊆free ∧ Generic (fun t : Raw→K=>∃ hp : NativePivotGuard0203 (Read t) g p SY SZ,
        let R := normalizedPhysicalRow0203 (Read t) g p SY SZ hp
        span K (Set.range (nativeFixedBasicMat0534 R i j s).col) ⊔
          span K (Set.range (fun l:se=>ordinary0134 (R.donor l.val.1) (.inr l.val.2)))=⊤) := by
  classical
  intro orig Read hG hWitness
  obtain ⟨t₀,hp₀,s,hs,se,hse,hS⟩ := hWitness
  let M := (nativeFixedFullPoly0615 g p i j SY SZ s se).map (bind₁ orig)
  have hRank (t : Raw→K) (hp : NativePivotGuard0203 (Read t) g p SY SZ) :
      (M.map (eval t)).rank=(nativeFixedFullMat0615 (normalizedPhysicalRow0203 (Read t) g p SY SZ hp) i j s se).rank := by
    let y : NativeCoord0203 G I₀ J₀ B Q T W WP WC→K := fun l=>eval t (orig l)
    have hData : decodeNative0203 y=Read t :=
      congrArg decodeNative0203 (x2_cotype_mixed_native_origin_read2253 star e Next Out Own t)
    have hp' : NativePivotGuard0203 (decodeNative0203 y) g p SY SZ := hData.symm ▸ hp
    have he : M.map (eval t) = (nativeFixedFullPoly0615 g p i j SY SZ s se).map (eval y) := by
      ext r c
      exact eval₂Hom_bind₁ (RingHom.id K) t orig (nativeFixedFullPoly0615 g p i j SY SZ s se r c)
    rw [he,native_fixed_full_rank_read0615 y g p i j SY SZ hp'
      ((native_y_det_iff0245 y g SY).mpr hp'.yTop)
      ((native_z_det_iff0245 y g p SZ).mpr hp'.zTop) s se]
    have hAlign (a r : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (h : a=r)
        (ha : NativePivotGuard0203 a g p SY SZ) (hr : NativePivotGuard0203 r g p SY SZ) :
        normalizedPhysicalRow0203 a g p SY SZ ha=normalizedPhysicalRow0203 r g p SY SZ hr := by
      subst r
      rfl
    rw [hAlign _ _ hData hp' hp]
  have h0 : (M.map (eval t₀)).rank=Fintype.card I*Fintype.card J := by
    rw [hRank t₀ hp₀, native_fixed_full_rank_iff0615]
    exact hS
  refine ⟨s,hs,se,hse,((generic_rank_at_least_witness_0113 M t₀).and hG).mono ?_⟩
  intro t h
  refine ⟨h.2,?_⟩
  apply (native_fixed_full_rank_iff0615 _ i j s se).mp
  have hLe := h.1
  rw [h0,hRank t h.2] at hLe
  apply Nat.le_antisymm _ hLe
  exact (Matrix.rank_le_card_height _).trans (by rw [Fintype.card_prod])
#print axioms x2_mixed_fixed_full_generic0615
end RectangularH3.X2
