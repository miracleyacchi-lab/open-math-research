import PaperSelectPivot81
import PaperCrossCost76

/-! Apply pivot selection to the genuine independent tests at each cell.
The output uses coordinates of a single basis for the ambient value space. -/
namespace RectangularH3.Paper
open Matrix Module
open scoped BigOperators Matrix
universe u
variable {K E V C : Type u} [Field K] [Fintype E]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

noncomputable def cellTestMatrix81 {T : Type u} (b : Basis E K V) (f : T → Module.Dual K V) :
    Matrix T E K :=
  Matrix.of fun i e => f i (b e)

omit [FiniteDimensional K V] in
theorem cellTestMatrix_eval81 {T : Type u} (b : Basis E K V)
    (f : T → Module.Dual K V) (v : V) :
    (cellTestMatrix81 b f).mulVec (fun e => b.repr v e) = fun i => f i v := by
  funext i
  change ∑ e, f i (b e) * b.repr v e = f i v
  calc
    _ = f i (∑ e, (b.repr v e) • b e) := by
      rw [map_sum]
      simp only [map_smul,smul_eq_mul,mul_comm]
    _ = _ := congrArg (f i) (b.sum_repr v)

theorem actual_cell_pivots81 (b : Basis E K V) (T : C → Type u)
    [∀ c, Fintype (T c)] [∀ c, DecidableEq (T c)]
    (f : ∀ c, T c → Module.Dual K V) (hf : ∀ c, LinearIndependent K (f c)) :
    ∃ e : ∀ c, T c ↪ E, ∀ c, ((cellTestMatrix81 b (f c)).submatrix id (e c)).det ≠ 0 := by
  have h (c : C) : Function.Surjective (cellTestMatrix81 b (f c)).mulVec := by
    intro y
    obtain ⟨v,hv⟩ := eval_independent_duals76 (f c) (hf c) y
    exact ⟨fun e => b.repr v e, (cellTestMatrix_eval81 b (f c) v).trans hv⟩
  choose e he using fun c => select_pivot81 (cellTestMatrix81 b (f c)) (h c)
  exact ⟨e,he⟩

#print axioms actual_cell_pivots81
end RectangularH3.Paper
