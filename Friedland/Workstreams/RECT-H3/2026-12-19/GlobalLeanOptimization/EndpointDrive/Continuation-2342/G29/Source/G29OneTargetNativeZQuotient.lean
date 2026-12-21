import G29OneTargetNativeZPlacement
import G29OneTargetNativeCoordinateHead

namespace RectangularH3.G29OneTarget

theorem native_z_placement_exact_quotient (g : Fin 25)
    (loc : Fin 608 → Option (Fin (ell g.val))) :
    Function.Surjective (zPlaceProjection g) ∧ (zPlaceProjection g).ker =
      Submodule.span ℂ (Set.range (fun j : NativeZHead g =>
        nativeZPlacement g loc (zLabels2320 g j))) := by
  classical
  let e : NativeZHead g ↪ Fin 75 := ⟨zHeadCoord g, by
    intro j k h
    apply finSumFinEquiv.injective
    exact Fin.ext (congrArg (fun i : Fin 75 => i.val) h)⟩
  let t : Fin (ell g.val) ↪ Fin 75 := ⟨zTailCoord g,zTailCoord_injective g⟩
  have he (v j) : t v ≠ e j := zHeadCoord_ne_tail g j v
  have hn : Fintype.card (NativeZHead g) + Fintype.card (Fin (ell g.val)) = 75 := by
    simpa [NativeZHead,zHeadWidth] using native_z_dims g
  have h := native_tail_is_exact_quotient e t he hn (zPlaceProjection g)
    (fun _ _ => rfl)
  simpa only [nativeZPlacement_head] using h

#print axioms native_z_placement_exact_quotient
end RectangularH3.G29OneTarget
