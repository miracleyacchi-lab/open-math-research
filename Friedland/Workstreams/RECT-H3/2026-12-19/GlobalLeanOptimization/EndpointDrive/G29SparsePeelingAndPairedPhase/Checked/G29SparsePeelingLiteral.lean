import G29SparsePeelingTape
import G29LiteralRoleTransport

namespace RectangularH3.SparsePeeling

/-- On equal finite types a single checked inverse table gives both
surjectivity and injectivity. This avoids quadratic distinctness checks. -/
noncomputable def orderEquiv {n : ℕ} (f g : Fin n → Fin n)
    (h : ∀ i, g (f i) = i) : Fin n ≃ Fin n :=
  Equiv.ofBijective f ⟨Function.LeftInverse.injective h,
    Finite.surjective_of_injective (Function.LeftInverse.injective h)⟩

/-- Projected recipe columns are transposed relative to the supplied tape.
The coefficient readback is required for all positions, including zeros. -/
theorem literal_surj_of_tape {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (rr cc : Fin n ≃ Fin n)
    (rowFirst : Fin n → Bool) (d : Fin n → ℤ) (es : List (Edge n))
    (hd : (List.finRange n).all (fun i => decide (d i = 1 ∨ d i = -1)) = true)
    (he : es.all (Edge.check rowFirst) = true)
    (hread : ∀ i j, A (cc j) (rr i) = tapeMatrix d es i j) :
    Function.Surjective A.mulVec := by
  have hm : A.submatrix cc rr = (tapeMatrix d es).transpose := by
    ext i j
    exact hread j i
  have hB := (tape_bijective (K := K) rowFirst d es hd he).2
  have hu := Matrix.mulVec_surjective_iff_isUnit.mp hB
  have ht : Function.Surjective (A.submatrix cc rr).mulVec := by
    rw [hm]
    exact Matrix.mulVec_surjective_iff_isUnit.mpr (by simpa using hu)
  have ht' := RectangularH3.Packet.surj_mulVec_submatrix_equiv _ cc.symm rr.symm ht
  simpa [Matrix.submatrix_submatrix] using ht'

#print axioms orderEquiv
#print axioms literal_surj_of_tape
end RectangularH3.SparsePeeling
