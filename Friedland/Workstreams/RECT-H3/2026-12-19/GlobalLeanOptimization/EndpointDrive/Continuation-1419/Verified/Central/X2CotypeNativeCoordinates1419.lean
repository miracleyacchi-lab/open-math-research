import X2NativeParameterAction0203

namespace RectangularH3.X2

variable {K G I₀ J₀ : Type*} {B Q T W WP WC : G → Type*}

/-- The native chart's actual readable coordinates. This construction can
be instantiated in the common polynomial ring or in its base field. -/
def x2CotypeNativeCoordinates1419
    (s d : ∀ u, Site0203 B Q T u → K)
    (J : ∀u, Matrix I₀ (Site0203 B Q T u) K)
    (z : ∀u, Site0203 B Q T u → J₀ → K)
    (w : ∀u, Matrix (B u) (W u) K)
    (wp : ∀u, Matrix (B u) (WP u) K)
    (wc : ∀u, Matrix (B u) (WC u) K)
    (anchor : G → K) :
    NativeCoord0203 G I₀ J₀ B Q T W WP WC → K
  | .slope u i => s u i
  | .speed u i => d u i
  | .y u i j => J u j i
  | .z u i j => z u i j
  | .w u l i => w u i l
  | .wp u l i => wp u i l
  | .wc u l i => wc u i l
  | .anchor u => anchor u

/-- The eligible owner's reindexing is read on native label addresses,
including the original Q/T sites, each W-family and the untouched anchor. -/
theorem x2_cotype_native_coordinates_action1419
    (π : ∀ u, Equiv.Perm (B u))
    (s d : ∀ u, Site0203 B Q T u → K)
    (J : ∀u, Matrix I₀ (Site0203 B Q T u) K)
    (z : ∀u, Site0203 B Q T u → J₀ → K)
    (w : ∀u, Matrix (B u) (W u) K)
    (wp : ∀u, Matrix (B u) (WP u) K)
    (wc : ∀u, Matrix (B u) (WC u) K)
    (anchor : G → K) :
    x2CotypeNativeCoordinates1419
      (fun u i => s u (ownerSitePerm0134 (π u).symm i))
      (fun u i => d u (ownerSitePerm0134 (π u).symm i))
      (fun u => (J u).submatrix id (ownerSitePerm0134 (π u).symm))
      (fun u i => z u (ownerSitePerm0134 (π u).symm i))
      (fun u => (w u).submatrix (π u).symm id)
      (fun u => (wp u).submatrix (π u).symm id)
      (fun u => (wc u).submatrix (π u).symm id) anchor =
    x2CotypeNativeCoordinates1419 s d J z w wp wc anchor ∘ (nativeCoordPerm0203 π).symm := by
  funext i
  cases i <;> rfl

#print axioms x2_cotype_native_coordinates_action1419
end RectangularH3.X2
