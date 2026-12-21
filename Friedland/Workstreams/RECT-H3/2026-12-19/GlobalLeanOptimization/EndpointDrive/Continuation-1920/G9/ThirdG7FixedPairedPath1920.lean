import ThirdG7SymbolicStackedDiagonal1854
import ThirdG7UniformPathOpen1854

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I S : Type*} [Field K] [Fintype I] [Fintype S] [DecidableEq S]
variable {m k : ℕ} [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem g7_path_map_inverse {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (M : Matrix S S A) (hM : IsUnit M.det) :
    (M⁻¹).map f = (M.map f)⁻¹ := by
  have hD : IsUnit (M.map f).det := by
    change IsUnit (f.mapMatrix M).det
    rw [← f.map_det]
    exact hM.map f
  have h1 : M.map f * (M⁻¹).map f = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hM]
    exact Matrix.map_one f (map_zero f) (map_one f)
  calc
    _ = ((M.map f)⁻¹ * M.map f) * (M⁻¹).map f := by
      rw [Matrix.nonsing_inv_mul _ hD, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

omit [DecidableEq I] in
/-- The actual representative formula commutes with cumulative extension
of its rational path domain, not only with field specialization. -/
theorem g7_path_map_representative
    (d : MvPolynomial (Fin m) K) (d' : MvPolynomial (Fin k) K)
    (g : Localization.Away d →+* Localization.Away d')
    (M : Matrix S I (Localization.Away d)) (c : S ↪ I)
    (hp : IsUnit (M.submatrix id c).det)
    (v : S → Localization.Away d)
    (w : {j // j ∉ Set.range c} → Localization.Away d) :
    (fun i => g (g7RationalRepresentativeFill d M c v w i)) =
      g7RationalRepresentativeFill d' (M.map g) c (g ∘ v) (g ∘ w) := by
  classical
  let A := M.submatrix id c
  let B : Matrix S {j // j ∉ Set.range c} (Localization.Away d) :=
    M.submatrix id Subtype.val
  let e := centrePivotPartition c c.injective
  have hV : g ∘ (v - B *ᵥ w) = (g ∘ v) - B.map g *ᵥ (g ∘ w) := by
    funext i
    change g (v i - (B *ᵥ w) i) = g (v i) - (B.map g *ᵥ (g ∘ w)) i
    rw [map_sub, RingHom.map_mulVec]
  funext i
  change g (Sum.elim (A⁻¹ *ᵥ (v - B *ᵥ w)) w (e.symm i)) =
    Sum.elim ((A.map g)⁻¹ *ᵥ ((g ∘ v) - B.map g *ᵥ (g ∘ w))) (g ∘ w) (e.symm i)
  cases e.symm i with
  | inl j =>
      change g ((A⁻¹ *ᵥ (v - B *ᵥ w)) j) =
        (((A.map g)⁻¹) *ᵥ ((g ∘ v) - B.map g *ᵥ (g ∘ w))) j
      rw [RingHom.map_mulVec, g7_path_map_inverse g A hp,hV]
  | inr j => rfl

/-- The selected actual residual diagonal coefficient is the very same
coefficient after adjoining its numerator; no second frame is selected. -/
theorem g7_path_map_symbolic_test
    (d : MvPolynomial (Fin m) K) (d' : MvPolynomial (Fin k) K)
    (g : Localization.Away d →+* Localization.Away d')
    (M : Matrix S I (Localization.Away d)) (c : S ↪ I)
    (hp : IsUnit (M.submatrix id c).det) (x : I → Localization.Away d)
    (j : {i // i ∉ Set.range c}) :
    g (g7SymbolicStackedTest d M c x j) =
      g7SymbolicStackedTest d' (M.map g) c (g ∘ x) j := by
  classical
  let e : {i // i ∉ Set.range c} → Localization.Away d := Pi.single j 1
  have h0 : (g ∘ (0 : S → Localization.Away d)) = 0 := funext fun _ => map_zero g
  have he : g ∘ e = Pi.single j 1 := by
    funext q
    change g (e q) = _
    by_cases h : q = j
    · subst q; simp [e]
    · simp [e,h]
  change g (dotProduct x (g7RationalRepresentativeFill d M c 0 e)) = _
  rw [RingHom.map_dotProduct]
  change dotProduct (g ∘ x) (fun i => g (g7RationalRepresentativeFill d M c 0 e i)) = _
  rw [g7_path_map_representative d d' g M c hp,h0,he]
  rfl

#print axioms g7_path_map_representative
#print axioms g7_path_map_symbolic_test
end RectangularH3.ThirdG9
