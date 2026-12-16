import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A height-h cut of a q-dimensional parent costs h(q-h) scalars.
    The fixed pivot rows are constants and must not be counted as
    independent parameters. -/
namespace RectangularH3.FortyEight
open Set Algebra Matrix
variable {K E : Type*} [CommRing K] [Field E] [Algebra K E] {q l : ℕ}

theorem cut_parameter26 (t : Fin l ↪ Fin q) (Y : Matrix (Fin q) (Fin l) E)
    (h : Y.submatrix t id = 1) :
    ∃ D : Finset E, D.card ≤ (q-l)*l ∧
      ∀ i j, Y i j ∈ Algebra.adjoin K (D : Set E) := by
  classical
  let O := ((range t)ᶜ : Set (Fin q))
  let _ : Fintype O := inferInstance
  let D := Finset.univ.image (fun u : O × Fin l => Y u.1.val u.2)
  refine ⟨D, ?_, ?_⟩
  · have hO : Fintype.card O = q - l := by
      rw [Fintype.card_compl_set,Fintype.card_range t,Fintype.card_fin,Fintype.card_fin]
    exact Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_prod,hO,Fintype.card_fin])
  · intro i j
    by_cases hi : i ∈ range t
    · obtain ⟨s,rfl⟩ := hi
      have hs := congrFun (congrFun h s) j
      change Y (t s) j = (1 : Matrix (Fin l) (Fin l) E) s j at hs
      rw [hs,Matrix.one_apply]
      split <;> simp
    · exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ (Finset.mem_univ ((⟨i,hi⟩ : O),j)))

#print axioms cut_parameter26
end RectangularH3.FortyEight
