import PaperGaleCoordinateRank84
import Mathlib.Algebra.Polynomial.Derivative

/-! Converting all coordinates of a polynomial kernel section back to
literal marked support words preserves both evaluation and first jets. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Polynomial BigOperators
variable {K I E : Type} [Field K]
variable {J : I → Type} [∀ i, Fintype (J i)]

noncomputable def physicalWords91
    (L : I → Submodule K (E → K)) (b : ∀ i, Basis (J i) K (L i))
    (a : (Σ i, J i) → K[X]) : Matrix E I K[X] :=
  Matrix.of fun e i => ∑ j, C ((b i j : E → K) e) * a ⟨i,j⟩

theorem physicalWord_eval91
    (L : I → Submodule K (E → K)) (b : ∀ i, Basis (J i) K (L i))
    (a : (Σ i, J i) → K[X]) (t : K) (i : I) (e : E) :
    (physicalWords91 L b a e i).eval t =
      (((flattenBasis84 L b).symm (fun j => (a j).eval t)) i : E → K) e := by
  let u := (flattenBasis84 L b).symm (fun j => (a j).eval t)
  have h := congrFun ((flattenBasis84 L b).apply_symm_apply (fun j => (a j).eval t))
  have he := congrArg (fun x : L i => (x : E → K) e) ((b i).sum_repr (u i))
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul] at he
  change (∑ j, C ((b i j : E → K) e) * a ⟨i,j⟩).eval t = (u i : E → K) e
  calc
    _ = ∑ j, (b i j : E → K) e * (a ⟨i,j⟩).eval t := by
      simp only [eval_finsetSum,eval_mul,eval_C]
    _ = ∑ j, (b i).repr (u i) j * (b i j : E → K) e := by
      apply Finset.sum_congr rfl
      intro j _
      change (b i j : E → K) e * (a ⟨i,j⟩).eval t =
        (flattenBasis84 L b u) ⟨i,j⟩ * (b i j : E → K) e
      rw [h ⟨i,j⟩,mul_comm]
    _ = _ := he

theorem physicalWord_jet91
    (L : I → Submodule K (E → K)) (b : ∀ i, Basis (J i) K (L i))
    (a : (Σ i, J i) → K[X]) (t : K) (i : I) (e : E) :
    (physicalWords91 L b a e i).derivative.eval t =
      (((flattenBasis84 L b).symm (fun j => (a j).derivative.eval t)) i : E → K) e := by
  have h : (physicalWords91 L b a e i).derivative =
      physicalWords91 L b (fun j => (a j).derivative) e i := by
    change (∑ j, C ((b i j : E → K) e) * a ⟨i,j⟩).derivative =
      ∑ j, C ((b i j : E → K) e) * (a ⟨i,j⟩).derivative
    simp only [derivative_sum,derivative_mul,derivative_C,zero_mul,zero_add]
  rw [h]
  exact physicalWord_eval91 L b (fun j => (a j).derivative) t i e

#print axioms physicalWord_eval91
#print axioms physicalWord_jet91
end RectangularH3.Paper
