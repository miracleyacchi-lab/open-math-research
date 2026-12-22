import X2CotypeActualNativeChart1444

namespace RectangularH3.X2
open Matrix

variable {K G I₀ J₀ I J Ω : Type*} [Field K]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ : G → Type*}
variable [∀g,Fintype (B g)] [∀g,Fintype (Q g)] [∀g,Fintype (T g)]
variable [∀g,DecidableEq (B g)] [∀g,DecidableEq (Q g)] [∀g,DecidableEq (T g)]
variable [∀g,Fintype (W g)] [∀g,Fintype (V₁ g)] [∀g,Fintype (V₂ g)] [∀g,Fintype (V₃ g)]

local notation "F" => Site0203 B Q T
local notation "Slots" =>
  (fun g => CotypeOwnerSlot1444 (B g) (Q g ⊕ T g) J₀ (W g) (WP g) (OC g) (EC g)
    (WC g) (V₁ g) (V₂ g) (V₃ g))
local notation "Raw" => (Ω ⊕ (Σ g, Slots g))


/-- Only invariant physical conditions belong to the guard. Selected
Hall minors are not part of this predicate. -/
def cotypeNativeGuard1444 {V : G → Type*}
    (star : ∀g,Q g ⊕ T g)
    (e : ∀g,F g ≃ W g ⊕ (WP g ⊕ OC g) ⊕ EC g)
    (Next : (Ω → K) → ∀g, Matrix I₀ (V₁ g) K)
    (Out : (Ω → K) → ∀g, Matrix I₀ (V₂ g) K)
    (Own : (Ω → K) → ∀g, Matrix I₀ (V₃ g) K)
    (g p : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (Pnext : (Ω → K) → ∀u,(I₀ → K) →ₗ[K] (V u → K))
    (t : Raw → K) : Prop :=
  let q := decodeNative0203 (x2CotypeNativeChart1444 star e Next Out Own t)
  (∀ u b, t (.inr ⟨u,.slope (.inl b)⟩) ≠ t (.inr ⟨u,.slope (.inr (star u))⟩)) ∧
  (∀u,(cotypeOwnerSource1444 (fun j => t (.inr ⟨u,j⟩)) (star u) (e u)).det ≠ 0) ∧
  NativePivotGuard0203 q g p SY SZ ∧ NativeKernelCondition0203 q (Pnext (t ∘ Sum.inl))

/-- Whole-owner native hInv for the actual fixed cofactor chart on its
physical guard. This statement establishes closure, not guard nonemptiness. -/
theorem x2_cotype_native_hInv1444 {V : G → Type*}
    (star : ∀g,Q g ⊕ T g)
    (e : ∀g,F g ≃ W g ⊕ (WP g ⊕ OC g) ⊕ EC g)
    (Next : (Ω → K) → ∀g, Matrix I₀ (V₁ g) K)
    (Out : (Ω → K) → ∀g, Matrix I₀ (V₂ g) K)
    (Own : (Ω → K) → ∀g, Matrix I₀ (V₃ g) K)
    (g p : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (Pnext : (Ω → K) → ∀u,(I₀ → K) →ₗ[K] (V u → K))
    (t : Raw → K) (ht : cotypeNativeGuard1444 star e Next Out Own g p SY SZ Pnext t)
    (π : ∀g,Equiv.Perm (B g)) :
    ∃ t', t' ∘ Sum.inl = t ∘ Sum.inl ∧ cotypeNativeGuard1444 star e Next Out Own g p SY SZ Pnext t' ∧
      x2CotypeNativeChart1444 star e Next Out Own t' =
        x2CotypeNativeChart1444 star e Next Out Own t ∘ (nativeCoordPerm0203 π).symm := by
  rcases ht with ⟨hs,hd,hPivot,hKer⟩
  let t' := x2CotypeRawAssignment1444 π t
  obtain ⟨hs',hd',he⟩ := x2_cotype_native_chart_orbit1444 star e Next Out Own t hs hd π
  refine ⟨t',rfl,⟨hs',hd',?_⟩,he⟩
  change NativePivotGuard0203 (decodeNative0203 (x2CotypeNativeChart1444 star e Next Out Own t'))
    g p SY SZ ∧
    NativeKernelCondition0203 (decodeNative0203 (x2CotypeNativeChart1444 star e Next Out Own t'))
      (Pnext (t ∘ Sum.inl))
  rw [he]
  exact native_coordinate_guard_action0203 _ π g p SY SZ hPivot (Pnext := Pnext (t ∘ Sum.inl)) hKer

#print axioms x2_cotype_native_hInv1444
end RectangularH3.X2
