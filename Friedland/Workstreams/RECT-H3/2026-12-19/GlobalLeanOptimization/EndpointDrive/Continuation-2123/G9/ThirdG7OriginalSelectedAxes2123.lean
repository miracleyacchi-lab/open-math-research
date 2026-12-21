import ThirdG7SelectLiteralPivot2123

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J P T : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P]
  [DecidableEq P] [Fintype T] [LinearOrder T] {m : ℕ}

omit [Fintype T] in
/-- The left and right matrices used by a fixed discrete code are the
earlier physical donors at one original point. This exposes the exact
entry-wise readback previously used internally by the prefix selector. -/
theorem g7_original_prefix_frames_readback
    (d : MvPolynomial (Fin m) K) (z : Fin m → K) (hd : eval z d ≠ 0)
    (N : Matrix I J (Localization.Away d)) (r : P → I) (c : P → J)
    (hp : IsUnit (N.submatrix r c).det) (sel : T → Prop)
    (X : T → I → Localization.Away d) (Y : T → J → Localization.Away d) (j : T) :
    let f := g7PathEval d z hd
    let M := N.map f
    let U := fun j i => f (X j i)
    let V := fun j i => f (Y j i)
    (g7PathPrefixLeft d N c sel X j).map f = g7PrefixL M c sel U j ∧
      (g7PathPrefixRight d N r c sel Y j).map f = g7PrefixR M r c sel V j := by
  dsimp only
  let f := g7PathEval d z hd
  let F := f.toRingHom
  constructor
  · ext i a
    change F ((X a.val ᵥ* N.submatrix id c) i) =
      ((F ∘ X a.val) ᵥ* (N.submatrix id c).map F) i
    exact RingHom.map_vecMul F _ _ _
  · ext a i
    let A := N.submatrix r c
    let y := N.submatrix r id *ᵥ Y a.val
    have hA : IsUnit (A.submatrix id id).det := hp
    have h := congrFun (g7_rational_prefix_lift_readback d z hd A id hA y) i
    change F ((A⁻¹ *ᵥ y) i) = (((A.map F)⁻¹) *ᵥ (F ∘ y)) i at h
    change F ((A⁻¹ *ᵥ y) i) =
      (((A.map F)⁻¹) *ᵥ ((N.submatrix r id).map F *ᵥ (F ∘ Y a.val))) i
    have hy : F ∘ y = (N.submatrix r id).map F *ᵥ (F ∘ Y a.val) :=
      funext fun j => RingHom.map_mulVec F _ _ j
    rwa [hy] at h

variable {p q : ℕ}

omit [Fintype T] in
/-- These are the annihilator equations for precisely the discrete code's
selected old donor rows/columns, not for a new choice of centre basis.
It is enough to have the original diagonal and two ordinary star tests. -/
theorem g7_fixed_donor_annihilator_inputs
    (M : Matrix I J K) (r : P → I) (c : P → J) (hr : M.rank = Fintype.card P)
    (hp : (M.submatrix r c).det ≠ 0) (sel : T → Prop)
    (X : T → I → K) (Y : T → J → K) (j : T)
    (C : G7LiteralFixedPivot P (EarlierChosen sel j) p q)
    (hdiag : ∀ j, dotProduct (X j) (M *ᵥ Y j) = 0)
    (hstar : ∀ i j, i < j → sel i →
      dotProduct (X i) (M *ᵥ Y j) = 0 ∧ dotProduct (X j) (M *ᵥ Y i) = 0) :
    let U := (g7PrefixL M c sel X j).submatrix id C.c.v
    let V := (g7PrefixR M r c sel Y j).submatrix C.c.s id
    let x := donorFirstCoords M c (X j)
    let y := donorSecondCoords M r c (Y j)
    V * U = 0 ∧ V *ᵥ x = 0 ∧ Uᵀ *ᵥ y = 0 ∧ dotProduct x y = 0 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · ext a b
    change dotProduct (donorSecondCoords M r c (Y (C.c.s a).val))
      (donorFirstCoords M c (X (C.c.v b).val)) = 0
    rw [dotProduct_comm, ← donor_coords_literal_eval M r c hr hp]
    rcases lt_trichotomy (C.c.v b).val (C.c.s a).val with h | h | h
    · exact (hstar _ _ h (C.c.v b).property.2).1
    · rw [h]; exact hdiag _
    · exact (hstar _ _ h (C.c.s a).property.2).2
  · funext b
    change dotProduct (donorSecondCoords M r c (Y (C.c.s b).val))
      (donorFirstCoords M c (X j)) = 0
    rw [dotProduct_comm]
    exact (donor_coords_literal_eval M r c hr hp _ _).symm.trans
      ((hstar _ _ (C.c.s b).property.1 (C.c.s b).property.2).2)
  · funext a
    change dotProduct (donorFirstCoords M c (X (C.c.v a).val))
      (donorSecondCoords M r c (Y j)) = 0
    exact (donor_coords_literal_eval M r c hr hp _ _).symm.trans
      ((hstar _ _ (C.c.v a).property.1 (C.c.v a).property.2).1)
  · exact (donor_coords_literal_eval M r c hr hp _ _).symm.trans (hdiag j)

#print axioms g7_original_prefix_frames_readback
#print axioms g7_fixed_donor_annihilator_inputs
end RectangularH3.ThirdG9
