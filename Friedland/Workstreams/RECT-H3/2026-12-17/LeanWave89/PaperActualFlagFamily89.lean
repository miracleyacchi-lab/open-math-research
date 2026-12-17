import PaperNestedFlag89

/-! Choose the outer chart once; every actual included marked plane has a
graph in those same coordinates. This includes the retained Gale support. -/
namespace RectangularH3.Paper
open Matrix
open scoped Matrix
variable {K I J L : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq J]

theorem actual_flag_family89 (A : Matrix I J K) (P : L → Type)
    [∀ l,Fintype (P l)] [∀ l,DecidableEq (P l)]
    (B : ∀ l, Matrix I (P l) K)
    (hA : LinearIndependent K A.col)
    (hB : ∀ l,LinearIndependent K (B l).col)
    (incl : ∀ l,Set.range (B l).mulVec ⊆ Set.range A.mulVec) :
    ∃ (e : J ↪ I) (T : Matrix {i : I // i∉Set.range e} J K)
      (s : ∀ l,P l ↪ J)
      (U : ∀ l,Matrix {j : J // j∉Set.range (s l)} (P l) K),
      Set.range (pivotGraph89 e T).mulVec = Set.range A.mulVec ∧
      ∀ l,Set.range (pivotGraph89 e T * pivotGraph89 (s l) (U l)).mulVec =
        Set.range (B l).mulVec := by
  classical
  obtain ⟨e,he⟩ := choose_physical_rows89 A hA
  obtain ⟨N,hN,hr⟩ := normalized_physical_basis89 A e he
  have h (l : L) : Set.range (B l).mulVec ⊆ Set.range N.mulVec := by
    rw [hr]
    exact incl l
  have inner (l : L) := nested_physical_graph89 N (B l) (h l) (hB l)
  choose s U hU using inner
  refine ⟨e,(fun i j => N i.val j),s,U,?_,?_⟩
  · rw [pivot_graph_recovers89 e N hN,hr]
  · intro l
    rw [pivot_graph_recovers89 e N hN]
    exact hU l

#print axioms actual_flag_family89
end RectangularH3.Paper
