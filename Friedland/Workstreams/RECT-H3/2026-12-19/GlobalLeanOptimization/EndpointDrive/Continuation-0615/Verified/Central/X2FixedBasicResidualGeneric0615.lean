import X2NativeFixedBasicRank0534
import Mathlib.LinearAlgebra.Isomorphisms
import X2MixedPivotOpen0338
import X2CotypeMixedNativeOrigin2253
import X2CotypeRawOpen1352
import Mathlib.Algebra.MvPolynomial.Monad

namespace RectangularH3.X2
open Matrix Module Submodule RectangularH3.X1
variable {K G I J : Type*} [Field K]
variable {B Q T W WP WC : G→Type*}
variable [∀u,Fintype (B u)] [Fintype I] [Fintype J]

/-- Exact residual quotient after inserting the genuine selected basic
columns. Independence is the actual Hall/Rado conclusion modulo H0,
not an assumed dimension of the whole receiver. -/
theorem x2_fixed_basic_remaining0615
    (R : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (s : Finset (rawBasic0134 (B:=B))) :
    let H := span K (Set.range (R.core i j))
    let y := fun l:s=>ordinary0134 (R.donor l.val.1) (.inl l.val.2)
    LinearIndependent K (H.mkQ ∘ y) →
    finrank K ((I×J→K) ⧸ span K (Set.range (nativeFixedBasicMat0534 R i j s).col)) =
      finrank K ((I×J→K) ⧸ H)-s.card := by
  classical
  intro H y hLI
  let S := span K (Set.range y)
  have hSpan : span K (Set.range (nativeFixedBasicMat0534 R i j s).col)=H⊔S := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      cases l with
      | inl l => exact (show H≤H⊔S from le_sup_left) (Submodule.subset_span ⟨l,rfl⟩)
      | inr l => exact (show S≤H⊔S from le_sup_right) (Submodule.subset_span ⟨l,rfl⟩)
    · apply sup_le <;> apply Submodule.span_le.mpr
      · rintro _ ⟨l,rfl⟩
        exact Submodule.subset_span ⟨.inl l,rfl⟩
      · rintro _ ⟨l,rfl⟩
        exact Submodule.subset_span ⟨.inr l,rfl⟩
  have hMap : S.map H.mkQ=span K (Set.range (H.mkQ ∘ y)) := by
    rw [show S=span K (Set.range y) from rfl,Submodule.map_span,Set.range_comp]
  rw [hSpan,←(Submodule.quotientQuotientEquivQuotientSup H S).finrank_eq,
    Submodule.finrank_quotient,hMap,finrank_span_eq_card hLI,Fintype.card_coe]
#print axioms x2_fixed_basic_remaining0615
end RectangularH3.X2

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
theorem x2_mixed_fixed_basic_lower_generic0615
    (star : ∀u,Option (Q u⊕T u)) (e : ∀u,F u≃W u⊕(WP u⊕OC u)⊕EC u)
    (Next : ∀u,Matrix I₀ (V₁ u) (MvPolynomial Ω K))
    (Out : ∀u,Matrix I₀ (V₂ u) (MvPolynomial Ω K))
    (Own : ∀u,Matrix I₀ (V₃ u) (MvPolynomial Ω K))
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (s : Finset (rawBasic0134 (B:=B))) (need : ℕ) :
    let _orig := x2CotypeMixedNativeOrigin2253 (WC:=WC) (J₀:=J₀) star e Next Out Own
    let Read t := decodeNative0203 (x2CotypeMixedNativeChart2253 star e
      (fun x u=>(Next u).map (eval x)) (fun x u=>(Out u).map (eval x))
      (fun x u=>(Own u).map (eval x)) t)
    Generic (fun t : Raw→K=>NativePivotGuard0203 (Read t) g p SY SZ) →
    (∃ t : Raw→K, ∃ hp : NativePivotGuard0203 (Read t) g p SY SZ,
      let R := normalizedPhysicalRow0203 (Read t) g p SY SZ hp
      finrank K ((I×J→K) ⧸ span K (Set.range (nativeFixedBasicMat0534 R i j s).col))≤need) →
      Generic (fun t : Raw→K=>∃ hp : NativePivotGuard0203 (Read t) g p SY SZ,
        let R := normalizedPhysicalRow0203 (Read t) g p SY SZ hp
        finrank K ((I×J→K) ⧸ span K (Set.range (nativeFixedBasicMat0534 R i j s).col))≤need) := by
  classical
  intro orig Read hG hWitness
  obtain ⟨t₀,hp₀,hS⟩ := hWitness
  let M := (nativeFixedBasicPoly0534 g p i j SY SZ s).map (bind₁ orig)
  have hRank (t : Raw→K) (hp : NativePivotGuard0203 (Read t) g p SY SZ) :
      (M.map (eval t)).rank=(nativeFixedBasicMat0534 (normalizedPhysicalRow0203 (Read t) g p SY SZ hp) i j s).rank := by
    let y : NativeCoord0203 G I₀ J₀ B Q T W WP WC→K := fun l=>eval t (orig l)
    have hData : decodeNative0203 y=Read t :=
      congrArg decodeNative0203 (x2_cotype_mixed_native_origin_read2253 star e Next Out Own t)
    have hp' : NativePivotGuard0203 (decodeNative0203 y) g p SY SZ := hData.symm ▸ hp
    have he : M.map (eval t) = (nativeFixedBasicPoly0534 g p i j SY SZ s).map (eval y) := by
      ext r c
      exact eval₂Hom_bind₁ (RingHom.id K) t orig (nativeFixedBasicPoly0534 g p i j SY SZ s r c)
    rw [he,native_fixed_basic_rank_read0534 y g p i j SY SZ hp'
      ((native_y_det_iff0245 y g SY).mpr hp'.yTop)
      ((native_z_det_iff0245 y g p SZ).mpr hp'.zTop) s]
    have hAlign (a r : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (h : a=r)
        (ha : NativePivotGuard0203 a g p SY SZ) (hr : NativePivotGuard0203 r g p SY SZ) :
        normalizedPhysicalRow0203 a g p SY SZ ha=normalizedPhysicalRow0203 r g p SY SZ hr := by
      subst r
      rfl
    rw [hAlign _ _ hData hp' hp]
  have h0 : finrank K (I×J→K)-need≤(M.map (eval t₀)).rank := by
    rw [hRank t₀ hp₀,Matrix.rank_eq_finrank_span_cols]
    have h := (span K (Set.range (nativeFixedBasicMat0534 (normalizedPhysicalRow0203 (Read t₀) g p SY SZ hp₀) i j s).col)).finrank_quotient_add_finrank
    omega
  apply ((generic_rank_at_least_witness_0113 M t₀).and hG).mono
  intro t h
  refine ⟨h.2,?_⟩
  have hLe := h0.trans h.1
  rw [hRank t h.2,Matrix.rank_eq_finrank_span_cols] at hLe
  have hD := (span K (Set.range (nativeFixedBasicMat0534 (normalizedPhysicalRow0203 (Read t) g p SY SZ h.2) i j s).col)).finrank_quotient_add_finrank
  omega
#print axioms x2_mixed_fixed_basic_lower_generic0615
end RectangularH3.X2
