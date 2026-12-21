import ThirdG7LiteralPrefixDomain1828
import ThirdG7RationalCentreTransport1759

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J P T : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P]
  [DecidableEq P] [Fintype T] [LinearOrder T] {m : ℕ}

noncomputable def g7PathPrefixLeft (d : MvPolynomial (Fin m) K)
    (N : Matrix I J (Localization.Away d)) (c : P → J) (sel : T → Prop)
    (X : T → I → Localization.Away d) (j : T) :
    Matrix P (EarlierChosen sel j) (Localization.Away d) :=
  fun i a => (X a.val ᵥ* N.submatrix id c) i

noncomputable def g7PathPrefixRight (d : MvPolynomial (Fin m) K)
    (N : Matrix I J (Localization.Away d)) (r : P → I) (c : P → J) (sel : T → Prop)
    (Y : T → J → Localization.Away d) (j : T) :
    Matrix (EarlierChosen sel j) P (Localization.Away d) :=
  fun a i => ((N.submatrix r c)⁻¹ *ᵥ (N.submatrix r id *ᵥ Y a.val)) i

/-- At the same path specialization, the old rank pivot converts literal
raw donor factors to their exact effective prior-centre matrices. The
denominator update is on the resulting actual prefix pivots. -/
theorem g7_literal_path_input_from_raw
    (d : MvPolynomial (Fin m) K) (z : Fin m → K) (hd : eval z d ≠ 0)
    (N : Matrix I J (Localization.Away d)) (r : P → I) (c : P → J)
    (hp : IsUnit (N.submatrix r c).det) (sel : T → Prop) [DecidablePred sel]
    (X : T → I → Localization.Away d) (Y : T → J → Localization.Away d)
    (hr : (N.map (g7PathEval d z hd)).rank = Fintype.card P)
    (hdiag : ∀ j, dotProduct (fun i => g7PathEval d z hd (X j i))
      ((N.map (g7PathEval d z hd)) *ᵥ fun i => g7PathEval d z hd (Y j i)) = 0)
    (hstar : ∀ i j, i < j → sel i →
      dotProduct (fun a => g7PathEval d z hd (X i a))
        ((N.map (g7PathEval d z hd)) *ᵥ fun b => g7PathEval d z hd (Y j b)) = 0 ∧
      dotProduct (fun a => g7PathEval d z hd (X j a))
        ((N.map (g7PathEval d z hd)) *ᵥ fun b => g7PathEval d z hd (Y i b)) = 0) :
    let f := g7PathEval d z hd
    let M := N.map f
    let U := fun j i => f (X j i)
    let V := fun j i => f (Y j i)
    (∀ j, (g7PathPrefixRight d N r c sel Y j).map f *
      (g7PathPrefixLeft d N c sel X j).map f = 0) ∧
    ∃ (C : ∀ j, G7LiteralPrefixPivots P (EarlierChosen sel j)
         (g7PrefixL M c sel U j).rank (g7PrefixR M r c sel V j).rank)
      (a : MvPolynomial (Fin m) K),
      eval z (d*a) ≠ 0 ∧
      ∀ j i, IsUnit ((IsLocalization.Away.awayToAwayRight (S := Localization.Away d)
        (P := Localization.Away (d*a)) d a)
          (g7PrefixPivotDetTape d (g7PathPrefixLeft d N c sel X j)
            (g7PathPrefixRight d N r c sel Y j) (C j) i)) := by
  classical
  dsimp only
  let f := g7PathEval d z hd
  let F := f.toRingHom
  have hdet : ((N.map f).submatrix r c).det ≠ 0 := by
    change ((N.submatrix r c).map f).det ≠ 0
    change (f.mapMatrix (N.submatrix r c)).det ≠ 0
    rw [← f.map_det]
    exact isUnit_iff_ne_zero.mp (hp.map f)
  let M := N.map f
  let U := fun j i => f (X j i)
  let V := fun j i => f (Y j i)
  have hL (j : T) : (g7PathPrefixLeft d N c sel X j).map f = g7PrefixL M c sel U j := by
    ext i a
    change F ((X a.val ᵥ* N.submatrix id c) i) =
      ((F ∘ X a.val) ᵥ* (N.submatrix id c).map F) i
    exact RingHom.map_vecMul F _ _ _
  have hR (j : T) : (g7PathPrefixRight d N r c sel Y j).map f = g7PrefixR M r c sel V j := by
    ext a i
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
  refine ⟨?_,g7_all_literal_prefix_domains M r c hr hdet sel U V
    hdiag hstar d z hd _ _ hL hR⟩
  intro j
  change (g7PathPrefixRight d N r c sel Y j).map f *
    (g7PathPrefixLeft d N c sel X j).map f = 0
  rw [hL,hR]
  ext b a
  change dotProduct (donorSecondCoords M r c (V b.val))
    (donorFirstCoords M c (U a.val)) = 0
  rw [dotProduct_comm, ← donor_coords_literal_eval M r c hr hdet]
  rcases lt_trichotomy a.val b.val with h | h | h
  · exact (hstar _ _ h a.property.2).1
  · rw [h]; exact hdiag _
  · exact (hstar _ _ h b.property.2).2

#print axioms g7_literal_path_input_from_raw
end RectangularH3.ThirdG9
