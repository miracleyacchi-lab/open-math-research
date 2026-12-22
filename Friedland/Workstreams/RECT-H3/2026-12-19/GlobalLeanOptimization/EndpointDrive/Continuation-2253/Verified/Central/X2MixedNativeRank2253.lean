import X2MixedNativeLocalWitness2253
import X2NormalizedSupportedProfile2113
import X2CotypeMixedNativeOrigin2253
import X2NativeProfileMatrix0245
import X2NativePivotGuard0245
import Mathlib.Algebra.MvPolynomial.Monad

namespace RectangularH3.X2
open Matrix MvPolynomial RectangularH3.X1
open scoped BigOperators

variable {K G I₀ J₀ I J Ω : Type*} [Field K]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ : G → Type*}
variable [∀g,Fintype (B g)] [∀g,Fintype (Q g)] [∀g,Fintype (T g)]
variable [∀g,DecidableEq (B g)] [∀g,DecidableEq (Q g)] [∀g,DecidableEq (T g)]
variable [∀g,Fintype (W g)] [∀g,Fintype (V₁ g)] [∀g,Fintype (V₂ g)] [∀g,Fintype (V₃ g)]

variable [Fintype I₀] [Fintype J₀] [Fintype I] [Fintype J]
variable [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]

local notation "F" => Site0203 B Q T
local notation "Slots" =>
  (fun g => CotypeOwnerSlot1444 (B g) (Q g ⊕ T g) J₀ (W g) (WP g) (OC g) (EC g)
    (WC g) (V₁ g) (V₂ g) (V₃ g))
local notation "Raw" => (Ω ⊕ (Σ g, Slots g))

/-- Insert the exact original active owners' H₀/free-column witness
into the original cotype polynomial ring with *fixed* e/SY/SZ.  This
returns an absolute rank witness for precisely that native profile
matrix, not a relative rank compared across different raw points. -/
theorem x2_mixed_native_rank_from_active_slots2253
    (star : ∀u,Option (Q u ⊕ T u)) (e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u)
    (Next : ∀u,Matrix I₀ (V₁ u) (MvPolynomial Ω K))
    (Out : ∀u,Matrix I₀ (V₂ u) (MvPolynomial Ω K))
    (Own : ∀u,Matrix I₀ (V₃ u) (MvPolynomial Ω K))
    (x : Ω → K) (Active : G → Prop)
    (g p i j : G) (s : Finset (rawBasic0134 (B:=B)))
    (hg : Active g) (hi : Active i) (hj : Active j) (hS : ∀ l ∈ s, Active l.1)
    (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (hP : NativePivotGuard0203 A g p SY SZ)
    (hOwner : ∀u, Active u → ∃ v : Slots u → K,
      (∀ l j,cotypeMixedOwnerFrame2253 v (star u) (e u) ((Next u).map (eval x)) ((Out u).map (eval x)) ((Own u).map (eval x)) j l =
        (A.donor u).y l j) ∧
      (∀ l,v (.slope l) = (A.donor u).slope l) ∧
      (∀ l,v (.speed l) = (A.donor u).speed l) ∧
      (∀ l j,v (.third l j) = (A.donor u).z l j) ∧
      (∀ l b,v (.w b l) = A.w u l b) ∧
      (∀ l b,∑ k : W u, v (.w b k) * v (.wp k l) = A.wp u l b) ∧
      (∀ l b,∑ k : W u, v (.w b k) * v (.wc k l) = A.wc u l b) ∧
      v .anchor = A.anchor u) :
    ∃ t : Raw → K, t ∘ Sum.inl = x ∧
      (((nativeProfileMatrix0245 g p i j SY SZ s).map
        (bind₁ (x2CotypeMixedNativeOrigin2253 star e Next Out Own))).map (eval t)).rank =
        (normalizedFullFree0203 A g p i j SY SZ hP s).rank := by
  let N := fun y u => (Next u).map (eval y)
  let O := fun y u => (Out u).map (eval y)
  let M := fun y u => (Own u).map (eval y)
  obtain ⟨t,ht,hZ,hPR,hAct⟩ := x2_mixed_native_local_witness2253 star e N O M x Active
    g p hg SY SZ A hP hOwner
  let orig := x2CotypeMixedNativeOrigin2253 (WC:=WC) (J₀:=J₀) star e Next Out Own
  let y : NativeCoord0203 G I₀ J₀ B Q T W WP WC → K := fun l => eval t (orig l)
  have hData : y = x2CotypeMixedNativeChart2253 star e N O M t :=
    x2_cotype_mixed_native_origin_read2253 star e Next Out Own t
  let R := decodeNative0203 (x2CotypeMixedNativeChart2253 star e N O M t)
  have hR : decodeNative0203 y = R := congrArg decodeNative0203 hData
  have hry : NativePivotGuard0203 (decodeNative0203 y) g p SY SZ := hR.symm ▸ hPR
  have hBY : nativeYMarked0203 R g = nativeYMarked0203 A g := by
    unfold nativeYMarked0203
    rw [(hAct g hg).1]
  have hSup := x2_normalized_supported_profile2113 A R g p i j SY SZ hP hPR s hBY hZ
    (hAct i hi).1 (hAct j hj).1 (hAct i hi).2.1 (hAct i hi).2.2.1
    (hAct j hj).2.1 (hAct j hj).2.2.2.1 (hAct j hj).2.2.2.2
    (fun l hl => congrArg (fun D => D.y (.inl l.2)) (hAct l.1 (hS l hl)).1)
  have hEval : (((nativeProfileMatrix0245 g p i j SY SZ s).map (bind₁ orig)).map (eval t)) =
      (nativeProfileMatrix0245 g p i j SY SZ s).map (eval y) := by
    ext r c
    exact eval₂Hom_bind₁ (RingHom.id K) t orig (nativeProfileMatrix0245 g p i j SY SZ s r c)
  refine ⟨t,ht,?_⟩
  change (((nativeProfileMatrix0245 g p i j SY SZ s).map (bind₁ orig)).map (eval t)).rank = _
  rw [hEval,native_profile_rank_read0245 y g p i j SY SZ hry
    ((native_y_det_iff0245 y g SY).mpr hry.yTop)
    ((native_z_det_iff0245 y g p SZ).mpr hry.zTop) s]
  have hAg (a r : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (h : a = r)
      (ha : NativePivotGuard0203 a g p SY SZ) (hr : NativePivotGuard0203 r g p SY SZ) :
      normalizedFullFree0203 a g p i j SY SZ ha s =
        normalizedFullFree0203 r g p i j SY SZ hr s := by
    subst r
    rfl
  rw [hAg _ _ hR hry hPR,hSup]

#print axioms x2_mixed_native_rank_from_active_slots2253
end RectangularH3.X2
