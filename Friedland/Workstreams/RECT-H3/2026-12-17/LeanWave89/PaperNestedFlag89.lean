import PaperPhysicalFlag89

/-! An actual included subspace is represented by a normalized graph inside
the chosen outer frame. No change-of-basis coefficients remain in the
parameter count of the small plane. -/
namespace RectangularH3.Paper
open Matrix
open scoped Matrix
variable {K I J P : Type} [Field K] [Fintype J] [Fintype P] [DecidableEq P]

theorem included_matrix_factors89 (A : Matrix I J K) (B : Matrix I P K)
    (h : Set.range B.mulVec ⊆ Set.range A.mulVec) :
    ∃ W : Matrix J P K, A*W = B := by
  classical
  have hh (p : P) : ∃ x, A *ᵥ x = B.col p := by
    apply h
    refine ⟨Pi.single p 1,?_⟩
    exact Matrix.mulVec_single_one B p
  choose x hx using hh
  let W : Matrix J P K := fun i p => x p i
  refine ⟨W,?_⟩
  ext i p
  exact congrFun (hx p) i

theorem nested_physical_graph89 (A : Matrix I J K) (B : Matrix I P K)
    (h : Set.range B.mulVec ⊆ Set.range A.mulVec)
    (hb : LinearIndependent K B.col) :
    ∃ (e : P ↪ J) (T : Matrix {j : J // j ∉ Set.range e} P K),
      Set.range (A * pivotGraph89 e T).mulVec = Set.range B.mulVec := by
  classical
  obtain ⟨W,hW⟩ := included_matrix_factors89 A B h
  have hi : Function.Injective B.mulVec := Matrix.mulVec_injective_iff.mpr hb
  have hW' : LinearIndependent K W.col := by
    apply Matrix.mulVec_injective_iff.mp
    intro u v huv
    apply hi
    rw [← hW, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv]
  obtain ⟨e,he⟩ := choose_physical_rows89 W hW'
  obtain ⟨N,hN,hr⟩ := normalized_physical_basis89 W e he
  refine ⟨e,(fun i j => N i.val j),?_⟩
  rw [pivot_graph_recovers89 e N hN, ← hW]
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨u,hu⟩ := hr ▸ (show N *ᵥ v ∈ Set.range N.mulVec from ⟨v,rfl⟩)
    refine ⟨u,?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu]
  · rintro ⟨v,rfl⟩
    obtain ⟨u,hu⟩ := hr.symm ▸ (show W *ᵥ v ∈ Set.range W.mulVec from ⟨v,rfl⟩)
    refine ⟨u,?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu]

#print axioms included_matrix_factors89
#print axioms nested_physical_graph89
end RectangularH3.Paper
