import ElevenScalarBasisComplete

namespace RectangularH3.ElevenCore
open Polynomial

def markLeft (i : Fin 5) : Fin 13 := ⟨i.val, by omega⟩
def markRight (i : Fin 5) : Fin 13 := ⟨8+i.val, by omega⟩

noncomputable def markedLeftPoly (z : Fin 13 → ℂ) :
    Unit ⊕ Fin 5 → Polynomial ℂ :=
  Sum.elim (fun _ => rootFactor leftNodes z)
    (fun i => swapLeft z leftNodes (markLeft i) (markRight i))

noncomputable def markedRightPoly (z : Fin 13 → ℂ) :
    Unit ⊕ Fin 5 → Polynomial ℂ :=
  Sum.elim (fun _ => rootFactor rightNodes z)
    (fun i => swapRight z rightNodes (markLeft i) (markRight i))

theorem marked_left_eval (z : Fin 13 → ℂ) (hz : Function.Injective z)
    (i j : Fin 5) :
    (markedLeftPoly z (Sum.inr j)).eval (z (markLeft i)) ≠ 0 ↔ i = j := by
  change (rootFactor (insert (markRight j) (leftNodes.erase (markLeft j))) z).eval
    (z (markLeft i)) ≠ 0 ↔ _
  rw [ne_eq, rootFactor_zero_iff _ z hz]
  simp [leftNodes,markLeft,markRight,Finset.mem_erase,Fin.ext_iff]
  omega

theorem marked_right_eval (z : Fin 13 → ℂ) (hz : Function.Injective z)
    (i j : Fin 5) :
    (markedRightPoly z (Sum.inr j)).eval (z (markRight i)) ≠ 0 ↔ i = j := by
  change (rootFactor (insert (markLeft j) (rightNodes.erase (markRight j))) z).eval
    (z (markRight i)) ≠ 0 ↔ _
  rw [ne_eq,rootFactor_zero_iff _ z hz]
  simp [rightNodes,markLeft,markRight,Finset.mem_erase,Fin.ext_iff]
  omega

theorem marked_left_independent (z : Fin 13 → ℂ) (hz : Function.Injective z) :
    LinearIndependent ℂ (markedLeftPoly z) := by
  apply scalar_swap_independence (rootFactor leftNodes z)
    (fun i : Fin 5 => markedLeftPoly z (Sum.inr i))
    (fun i => Polynomial.evalLinearMap (z (markLeft i)))
  · intro i
    exact (rootFactor_zero_iff _ z hz _).mpr (by simp [leftNodes,markLeft]; omega)
  · intro i
    exact (marked_left_eval z hz i i).mpr rfl
  · intro i j hij
    exact not_not.mp (fun h => hij ((marked_left_eval z hz i j).mp h))
  · intro h
    have he := congrArg (fun p : Polynomial ℂ => p.eval (z 8)) h
    exact (fun h => (by decide : (8 : Fin 13) ∉ leftNodes)
      ((rootFactor_zero_iff _ z hz _).mp h)) (by simpa using he)

theorem marked_right_independent (z : Fin 13 → ℂ) (hz : Function.Injective z) :
    LinearIndependent ℂ (markedRightPoly z) := by
  apply scalar_swap_independence (rootFactor rightNodes z)
    (fun i : Fin 5 => markedRightPoly z (Sum.inr i))
    (fun i => Polynomial.evalLinearMap (z (markRight i)))
  · intro i
    exact (rootFactor_zero_iff _ z hz _).mpr (by simp [rightNodes,markRight])
  · intro i
    exact (marked_right_eval z hz i i).mpr rfl
  · intro i j hij
    exact not_not.mp (fun h => hij ((marked_right_eval z hz i j).mp h))
  · intro h
    have he := congrArg (fun p : Polynomial ℂ => p.eval (z 0)) h
    exact (fun h => (by decide : (0 : Fin 13) ∉ rightNodes)
      ((rootFactor_zero_iff _ z hz _).mp h)) (by simpa using he)

end RectangularH3.ElevenCore
