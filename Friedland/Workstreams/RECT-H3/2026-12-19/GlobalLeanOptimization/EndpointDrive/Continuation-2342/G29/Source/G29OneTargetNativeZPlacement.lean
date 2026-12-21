import CyclicNativeRawGuard2320

namespace RectangularH3.G29OneTarget

def zHeadWidth (g : Fin 25) : Nat := M g.val + M (ownerPrev2320 g).val

theorem native_z_dims (g : Fin 25) : zHeadWidth g + ell g.val = 75 := by
  have h : ∀ f : Fin 25, zHeadWidth f + ell f.val = 75 := by decide +kernel
  exact h g

abbrev NativeZHead (g : Fin 25) := Fin (M g.val) ⊕ Fin (M (ownerPrev2320 g).val)

def zHeadCoord (g : Fin 25) (j : NativeZHead g) : Fin 75 :=
  Fin.castLE (Nat.le_of_add_right_le (le_of_eq (native_z_dims g)))
    (finSumFinEquiv j)

def zTailCoord (g : Fin 25) (v : Fin (ell g.val)) : Fin 75 :=
  ⟨zHeadWidth g + v.val, by have h := native_z_dims g; have hv := v.isLt; omega⟩

theorem zTailCoord_injective (g : Fin 25) : Function.Injective (zTailCoord g) := by
  intro v u h
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg (fun j : Fin 75 => j.val) h)

theorem zHeadCoord_ne_tail (g : Fin 25) (j : NativeZHead g) (v : Fin (ell g.val)) :
    zTailCoord g v ≠ zHeadCoord g j := by
  intro h
  have hh := congrArg (fun j : Fin 75 => j.val) h
  have hj := (finSumFinEquiv j).isLt
  change zHeadWidth g+v.val = (finSumFinEquiv j).val at hh
  unfold zHeadWidth at *
  omega

def zPlaceProjection (g : Fin 25) :
    (Fin 75 → ℂ) →ₗ[ℂ] (Fin (ell g.val) → ℂ) where
  toFun V v := V (zTailCoord g v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A single value per original point. The current and predecessor banks
are on their genuine head-coordinate labels, while other labels are open
for the reserved/filler assignment. -/
noncomputable def nativeZPlacement (g : Fin 25) (loc : Fin 608 → Option (Fin (ell g.val)))
    (p : Fin 608) : Fin 75 → ℂ := by
  classical
  exact if h : ∃ j : NativeZHead g, zLabels2320 g j = p then
    Pi.single (zHeadCoord g (Classical.choose h)) 1
  else match loc p with
    | none => 0
    | some v => Pi.single (zTailCoord g v) 1

theorem nativeZPlacement_head (g : Fin 25) (loc : Fin 608 → Option (Fin (ell g.val)))
    (j : NativeZHead g) :
    nativeZPlacement g loc (zLabels2320 g j) = Pi.single (zHeadCoord g j) 1 := by
  classical
  simp [nativeZPlacement]

theorem nativeZPlacement_head_projected (g : Fin 25)
    (loc : Fin 608 → Option (Fin (ell g.val))) (j : NativeZHead g) :
    zPlaceProjection g (nativeZPlacement g loc (zLabels2320 g j)) = 0 := by
  classical
  rw [nativeZPlacement_head]
  funext v
  change (Pi.single (zHeadCoord g j) (1:ℂ) : Fin 75 → ℂ) (zTailCoord g v) = 0
  simp [zHeadCoord_ne_tail]

theorem nativeZPlacement_literal (g : Fin 25)
    (loc : Fin 608 → Option (Fin (ell g.val))) (p : Fin 608) (v : Fin (ell g.val))
    (hn : p ∉ Set.range (zLabels2320 g)) (hv : loc p = some v) :
    zPlaceProjection g (nativeZPlacement g loc p) = Pi.single v (1:ℂ) := by
  classical
  unfold nativeZPlacement
  have hn' : ¬∃ j : NativeZHead g, zLabels2320 g j=p := fun h => hn h
  rw [dif_neg hn',hv]
  funext w
  change (Pi.single (zTailCoord g v) (1:ℂ) : Fin 75 → ℂ) (zTailCoord g w) = (Pi.single v (1:ℂ) : Fin (ell g.val) → ℂ) w
  simp [Pi.single_apply,(zTailCoord_injective g).eq_iff]

#print axioms nativeZPlacement_head_projected
#print axioms nativeZPlacement_literal
end RectangularH3.G29OneTarget
