import X2NativePivotGuard0245

namespace RectangularH3.X2
open MvPolynomial RectangularH3.Contact

variable {K G I₀ J₀ : Type*} [Field K] [Infinite K]
variable {B Q T W WP WC : G→Type*}
variable [∀ u,Fintype (B u)] [∀ u,Fintype (Q u)] [∀ u,Fintype (T u)]
variable [Fintype I₀] [Fintype J₀] [Fintype G]

/-- Every actual receiver pair deletes its own native frames, but all
pivots, separations and common witnesses are in ONE raw polynomial ring. -/
theorem native_all_receiver_pivot_guard0245
    (prev : G→G) (hprev : ∀ g,g≠prev g) (I J : G→Type*)
    (SY : ∀g,YTopSplit0203 K B Q T g I₀ (I g))
    (SZ : ∀g,ZTopSplit0203 K B Q T g (prev g) J₀ (J g)) :
    Generic (fun x : NativeCoord0203 G I₀ J₀ B Q T W WP WC→K =>
      ∀g,NativePivotGuard0203 (decodeNative0203 x) g (prev g) (SY g) (SZ g)) :=
  generic_forall (fun g => native_simple_guard_generic0245 g (prev g) (hprev g) (SY g) (SZ g))

#print axioms native_all_receiver_pivot_guard0245
end RectangularH3.X2
