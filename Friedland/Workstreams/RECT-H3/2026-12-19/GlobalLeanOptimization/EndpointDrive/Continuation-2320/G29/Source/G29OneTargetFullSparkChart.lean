import G29OneTargetInjectiveChart

namespace RectangularH3.G29OneTarget
open Matrix MvPolynomial

/-- For a fixed donor quotient with k coordinates, each prescribed k-column
restriction is invertible on a nonempty open of the actual raw square minors.
The same raw coefficient matrix works for *every* embedding of k columns. -/
theorem exists_full_spark_row_matrix {I : Type*} [Fintype I] (k : Nat) :
    ∃ V : Matrix (Fin k) I ℂ,
      ∀ s : Fin k ↪ I, Function.Injective (V.submatrix id s).mulVec := by
  classical
  have hchart (s : Fin k ↪ I) :
      RectangularH3.Packet.Chart (fun q : I × Fin k → ℂ =>
        Function.Injective ((Matrix.of fun l i => q (i,l)).submatrix id s).mulVec) := by
    let M : Matrix (Fin k) (Fin k) (MvPolynomial (I × Fin k) ℂ) :=
      Matrix.of fun l j => X (s j,l)
    let q : I × Fin k → ℂ := fun il => if s il.2 = il.1 then 1 else 0
    have he : M.map (eval q) = 1 := by
      ext l j
      simp [M,q,Matrix.one_apply,s.injective.eq_iff]
    have h0 : Function.Injective (M.map (eval q)).mulVec := by
      rw [he]
      intro a b h
      simpa using h
    apply (chart_injective_of_witness M q h0).mono
    intro x hx
    have hm : M.map (eval x) = (Matrix.of fun l i => x (i,l)).submatrix id s := by
      ext l j
      simp [M]
    rwa [←hm]
  obtain ⟨q,hq⟩ := (RectangularH3.Packet.Chart.all hchart).ex
  exact ⟨Matrix.of fun l i => q (i,l),hq⟩

#print axioms exists_full_spark_row_matrix
end RectangularH3.G29OneTarget
