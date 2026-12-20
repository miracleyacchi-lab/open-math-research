import WideSharedBlockAssembly

namespace RectangularH3.Packet
open scoped Matrix

/-- Transport a verified literal witness along physical row and recipe-column
equivalences; no finite-field reinterpretation occurs. -/
theorem surj_mulVec_submatrix_equiv {K I J I' J' : Type*} [NonUnitalNonAssocSemiring K]
    [Fintype J] [Fintype J'] (M : Matrix I J K)
    (er : I' ≃ I) (ec : J' ≃ J) (hM : Function.Surjective M.mulVec) :
    Function.Surjective (M.submatrix er ec).mulVec := by
  intro f
  obtain ⟨w, hw⟩ := hM (f ∘ er.symm)
  refine ⟨w ∘ ec, ?_⟩
  rw [Matrix.submatrix_mulVec_equiv]
  funext i
  have h : (w ∘ ec) ∘ ec.symm = w := by funext j; simp
  rw [h, hw]
  simp

noncomputable section
/-- The three *literal* factors, not merely the support or the determinant,
determine transport between two role-labelled blocks. -/
theorem wideBlock_surj_by_role {a b c r : Nat} {G G' J J' : Type*}
    [DecidableEq G] [DecidableEq G'] [Fintype J] [Fintype J']
    (classify : Fin c → G) (classify' : Fin c → G')
    (g : G) (g' : G') (T : J → WideRow r a b c) (T' : J' → WideRow r a b c)
    (x : ListOf r a) (y : ListOf r b) (x' : ListOf r a) (y' : ListOf r b)
    (er : WideBlockIndex classify' g' a b ≃ WideBlockIndex classify g a b)
    (ec : J' ≃ J)
    (hx : ∀ p j, valAt x' (T' j).1.1 p.1 = valAt x (T (ec j)).1.1 (er p).1)
    (hy : ∀ p j, valAt y' (T' j).1.2 p.2.1 = valAt y (T (ec j)).1.2 (er p).2.1)
    (hz : ∀ p j, (T' j).2 p.2.2.val = (T (ec j)).2 (er p).2.2.val)
    (h : Function.Surjective (wideBlock classify g T x y).mulVec) :
    Function.Surjective (wideBlock classify' g' T' x' y').mulVec := by
  have hm : wideBlock classify' g' T' x' y' =
      (wideBlock classify g T x y).submatrix er ec := by
    apply Matrix.ext
    intro p j
    simp only [wideBlock, Matrix.of_apply, Matrix.submatrix_apply, box, hx p j, hy p j, hz p j]
  rw [hm]
  exact surj_mulVec_submatrix_equiv _ er ec h

#print axioms surj_mulVec_submatrix_equiv
#print axioms wideBlock_surj_by_role
end
end RectangularH3.Packet
