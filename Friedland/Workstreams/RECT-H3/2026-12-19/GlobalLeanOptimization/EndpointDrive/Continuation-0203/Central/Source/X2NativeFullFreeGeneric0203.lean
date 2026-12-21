import X2NormalizedFullFreeAction0203
import X2NativeParameterAction0203
import X2GuardedRelativeRank0113

namespace RectangularH3.X2
open MvPolynomial RectangularH3.Contact RectangularH3.X1

variable {K G I₀ J₀ I J Choice : Type*} [Field K] [Infinite K] [Fintype G] [Fintype Choice]
variable {B Q T W WP WC : G → Type*}
variable [∀ u,Fintype (B u)] [∀ u,Fintype (Q u)] [∀ u,Fintype (T u)]
variable [∀ u,Fintype (W u)] [∀ u,Fintype (WP u)] [∀ u,Fintype (WC u)]
variable [Fintype I] [Fintype J] [DecidableEq (rawBasic0134 (B:=B))]

abbrev NativeFullCols0203 (i j : G) (s : ∀ u,Finset (B u)) :=
  coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j ⊕
    ((packBasicSelections0203 s) × J)

/-- Eliminate the rank-covariance input to generic_relative_rank_on_guard
by the actual original-label coordinate action. The polynomial family must
still be read back to the same normalized physical columns, on an admissible
guard; no assumption about arbitrary abstract projectors is made. -/
theorem native_whole_free_generic_profile0203
    (g prev i j : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g prev J₀ J)
    (sel : Choice → ∀ u,Finset (B u)) (base : Choice)
    (M : ∀ c : Choice,Matrix (I×J) (NativeFullCols0203 (J:=J) (Q:=Q) (T:=T)
      (W:=W) (WP:=WP) (WC:=WC) i j (sel c)) (MvPolynomial (NativeCoord0203 G I₀ J₀ B Q T W WP WC) K))
    (Guard : (NativeCoord0203 G I₀ J₀ B Q T W WP WC → K) → Prop)
    (hGuard : Generic Guard)
    (hInvariance : ∀ x, Guard x → ∀ π : ∀ u,Equiv.Perm (B u),
      Guard (x ∘ (nativeCoordPerm0203 π).symm))
    (hPhys : ∀ x,Guard x → NativePivotGuard0203 (decodeNative0203 x) g prev SY SZ)
    (hRead : ∀ x (hx : Guard x) c,
      ((M c).map (eval x)).rank =
        (normalizedFullFree0203 (decodeNative0203 x) g prev i j SY SZ (hPhys x hx)
          (packBasicSelections0203 (sel c))).rank) :
    ∃ δ : Choice → ℕ,
      (∀ a b, (fun u => (sel a u).card)=(fun u => (sel b u).card) → δ a=δ b) ∧
      Generic (fun x => Guard x ∧
        ∀ c, ((M c).map (eval x)).rank - ((M base).map (eval x)).rank = δ c) := by
  apply generic_relative_rank_on_guard_0113 base (fun c u => (sel c u).card) M Guard hGuard
  intro a b hab x hx
  obtain ⟨π,hπ⟩ := normalized_full_free_same_counts0203
    (decodeNative0203 x) g prev i j SY SZ (hPhys x hx) (sel a) (sel b)
    (fun u => congrFun hab u)
  let y := x ∘ (nativeCoordPerm0203 π).symm
  have hy : Guard y := hInvariance x hx π
  refine ⟨y,hy,?_⟩
  rw [hRead x hx,hRead y hy]
  have e : decodeNative0203 y=(decodeNative0203 x).relabel π :=
    decode_native_coordinate_action0203 x π
  have hAlign : ∀ (A A' : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC),
      A=A' → ∀ (hA : NativePivotGuard0203 A g prev SY SZ)
        (hA' : NativePivotGuard0203 A' g prev SY SZ),
        normalizedFullFree0203 A g prev i j SY SZ hA (packBasicSelections0203 (sel b)) =
        normalizedFullFree0203 A' g prev i j SY SZ hA' (packBasicSelections0203 (sel b)) := by
    intros A A' h hA hA'
    subst A'
    rfl
  rw [hAlign _ _ e _ (native_pivot_guard_action0203 (decodeNative0203 x) g prev SY SZ π (hPhys x hx))]
  exact hπ.symm

#print axioms native_whole_free_generic_profile0203
end RectangularH3.X2
