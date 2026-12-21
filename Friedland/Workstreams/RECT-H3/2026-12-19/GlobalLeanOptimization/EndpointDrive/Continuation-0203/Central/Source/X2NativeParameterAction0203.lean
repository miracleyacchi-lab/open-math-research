import X2ActualNormalizedReceiver0203
import X2NativeKernelFrame0203
import Mathlib.Algebra.MvPolynomial.Rename

namespace RectangularH3.X2

variable {K G I₀ J₀ I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}

/-- Literal addresses of all original datum coordinates. The frame
coefficient fields are interpreted on the physical incidence guard,
not treated as automatically valid at every affine assignment. -/
inductive NativeCoord0203 (G I₀ J₀ : Type*) (B Q T W WP WC : G → Type*)
  | slope (u : G) : Site0203 B Q T u → NativeCoord0203 G I₀ J₀ B Q T W WP WC
  | speed (u : G) : Site0203 B Q T u → NativeCoord0203 G I₀ J₀ B Q T W WP WC
  | y (u : G) : Site0203 B Q T u → I₀ → NativeCoord0203 G I₀ J₀ B Q T W WP WC
  | z (u : G) : Site0203 B Q T u → J₀ → NativeCoord0203 G I₀ J₀ B Q T W WP WC
  | w (u : G) : W u → B u → NativeCoord0203 G I₀ J₀ B Q T W WP WC
  | wp (u : G) : WP u → B u → NativeCoord0203 G I₀ J₀ B Q T W WP WC
  | wc (u : G) : WC u → B u → NativeCoord0203 G I₀ J₀ B Q T W WP WC
  | anchor : G → NativeCoord0203 G I₀ J₀ B Q T W WP WC

private def nativeRename0203 (π : ∀ u,Equiv.Perm (B u)) :
    NativeCoord0203 G I₀ J₀ B Q T W WP WC → NativeCoord0203 G I₀ J₀ B Q T W WP WC
  | .slope u h => .slope u (ownerSitePerm0134 (π u) h)
  | .speed u h => .speed u (ownerSitePerm0134 (π u) h)
  | .y u h r => .y u (ownerSitePerm0134 (π u) h) r
  | .z u h r => .z u (ownerSitePerm0134 (π u) h) r
  | .w u l b => .w u l (π u b)
  | .wp u l b => .wp u l (π u b)
  | .wc u l b => .wc u l (π u b)
  | .anchor u => .anchor u

def nativeCoordPerm0203 (π : ∀ u,Equiv.Perm (B u)) :
    Equiv.Perm (NativeCoord0203 G I₀ J₀ B Q T W WP WC) where
  toFun := nativeRename0203 π
  invFun := nativeRename0203 (fun u => (π u).symm)
  left_inv l := by
    cases l <;> simp [nativeRename0203,ownerSitePerm0134]
  right_inv l := by
    cases l <;> simp [nativeRename0203,ownerSitePerm0134]

def decodeNative0203 (x : NativeCoord0203 G I₀ J₀ B Q T W WP WC → K) :
    X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC :=
  ⟨fun u => ⟨fun h => x (.slope u h),fun h => x (.speed u h),
    fun h r => x (.y u h r),fun h r => x (.z u h r)⟩,
    fun u l b => x (.w u l b),fun u l b => x (.wp u l b),
    fun u l b => x (.wc u l b),fun u => x (.anchor u)⟩

theorem decode_native_coordinate_action0203
    (x : NativeCoord0203 G I₀ J₀ B Q T W WP WC → K)
    (π : ∀ u,Equiv.Perm (B u)) :
    decodeNative0203 (x ∘ (nativeCoordPerm0203 π).symm) =
      (decodeNative0203 x).relabel π := rfl

/-- Evaluation follows the same literal rename on the exact ONE
polynomial ring of original coordinates, not a new independently
specialized set of quotient coordinates. -/
theorem native_poly_rename_readback0203
    (x : NativeCoord0203 G I₀ J₀ B Q T W WP WC → K) (π : ∀u,Equiv.Perm (B u))
    (p : MvPolynomial (NativeCoord0203 G I₀ J₀ B Q T W WP WC) K) :
    MvPolynomial.eval (x ∘ (nativeCoordPerm0203 π).symm) p =
      MvPolynomial.eval x
        (MvPolynomial.rename (nativeCoordPerm0203 π).symm p) :=
  (MvPolynomial.eval_rename _ _ _).symm

variable [∀ u,Fintype (B u)] [∀ u,Fintype (Q u)] [∀ u,Fintype (T u)]

/-- Defensive exact formula for genuine kernel chart compatibility:
the full native kernel is supported on basic labels and there it is the
actual coefficient-frame span. The neighboring projections may be the
explicit normalized ones, which are fixed by the action. -/
def NativeKernelCondition0203 {V : G → Type*} (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (Pnext : ∀u, (I₀ → K) →ₗ[K] (V u → K)) : Prop :=
  ∀ u, LinearMap.ker ((Pnext u).comp (nativeFullY0203 (A.donor u))) =
    (Submodule.span K (Set.range (A.w u))).map nativeBasicLift0203

theorem native_coordinate_guard_action0203
    (x : NativeCoord0203 G I₀ J₀ B Q T W WP WC → K) (π : ∀ u,Equiv.Perm (B u))
    (g prev : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g prev J₀ J)
    (hp : NativePivotGuard0203 (decodeNative0203 x) g prev SY SZ)
    {V : G → Type*}
    (Pnext : ∀u, (I₀ → K) →ₗ[K] (V u → K))
    (hk : NativeKernelCondition0203 (decodeNative0203 x) Pnext) :
    NativePivotGuard0203 (decodeNative0203 (x ∘ (nativeCoordPerm0203 π).symm)) g prev SY SZ ∧
      NativeKernelCondition0203 (decodeNative0203 (x ∘ (nativeCoordPerm0203 π).symm)) Pnext := by
  rw [decode_native_coordinate_action0203]
  refine ⟨native_pivot_guard_action0203 _ g prev SY SZ π hp,?_⟩
  intro u
  exact native_full_kernel_frame_relabel0203 ((decodeNative0203 x).donor u)
    (Pnext u) ((decodeNative0203 x).w u) (π u) (hk u)

#print axioms decode_native_coordinate_action0203
#print axioms native_coordinate_guard_action0203
#print axioms native_poly_rename_readback0203

end RectangularH3.X2
