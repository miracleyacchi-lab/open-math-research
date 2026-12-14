import FourierRepair
import Mathlib.LinearAlgebra.Lagrange

/-! Realize the structured Fourier matrix by the rational coefficients of
the right chart. The *same* nodes and poles serve every left row. -/
namespace ResearchVerification.Friedland.RectH2.FourierPoles
open FourierMatching Polynomial Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

theorem barycentric {m : ℕ} (v : ℕ → ℂ) (lam : Fin (m+1) → ℂ)
    (hi : Function.Injective lam) (x : ℂ) (hx : ∀ i, x ≠ lam i) :
    poly v m x = (Lagrange.nodal univ lam).eval x *
      ∑ i, Lagrange.nodalWeight univ lam i * (x - lam i)⁻¹ * poly v m (lam i) := by
  let f : ℂ[X] := ∑ k ∈ range (m+1), C (v k) * X^k
  have he (y : ℂ) : f.eval y = poly v m y := by
    simp only [f,poly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  have hd : f.natDegree ≤ m := by
    apply natDegree_sum_le_of_forall_le
    intro i h
    exact natDegree_mul_le.trans (by simpa only [natDegree_C,natDegree_X_pow,zero_add]
      using (show 0+i ≤ m from by have := mem_range.mp h; omega))
  have hd' : f.degree < ↑(univ : Finset (Fin (m+1))).card := by
    rw [card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hd)
  have eq := Lagrange.eq_interpolate (v:=lam) hi.injOn hd'
  have hh := congrArg (Polynomial.eval x) eq
  rw [Lagrange.eval_interpolate_not_at_node _ (fun i _ => hx i)] at hh
  simpa only [he] using hh

variable {a g u d m : ℕ}
def chart (L : Fin (m+1) → Fin g → Fin a → ℂ) (lam : Fin (m+1) → ℂ)
    (z : Fin d → ℂ) (beta : Fin u → Fin d → ℂ) (x : Fin u → Fin 4 → ℂ) :
    Matrix (Fin g × Fin u) (Fin a × Fin d) ℂ :=
  fun r c => ∑ i, L i r.1 c.1 *
    (beta r.2 c.2 * lam i * (Lagrange.nodal univ (x r.2)).eval (z c.2) /
      ((z c.2-lam i) * (Lagrange.nodal univ (x r.2)).eval (lam i)))

theorem at_zero (z : Fin d → ℂ) (μ : Fin g → ℂ) (v : Fin g → ℕ → ℂ)
    (E : Fin u → Fin d) (H : Fin a → Fin g) (lam : Fin (m+1) → ℂ)
    (hi : Function.Injective lam) (hn : ∀ i,lam i ≠ 0)
    (hz : ∀ l,z l ≠ 0) (hd : ∀ l i,z l ≠ lam i) :
    ∃ L : Fin (m+1) → Fin g → Fin a → ℂ, ∃ beta : Fin u → Fin d → ℂ,
      (K z μ m v E H).rank ≤ (chart L lam z beta 0).rank := by
  let L := fun i j t => μ j ^ (H t).val * Lagrange.nodalWeight univ lam i *
    poly (v j) m (lam i) * lam i ^ 3
  let beta := fun b l => z l ^ (E b).val * (Lagrange.nodal univ lam).eval (z l) / z l ^ 4
  refine ⟨L,beta,?_⟩
  have he : K z μ m v E H =
      (chart L lam z beta 0).transpose.submatrix Prod.swap Prod.swap := by
    ext ⟨l,t⟩ ⟨b,j⟩
    change z l ^ (E b).val * μ j ^ (H t).val * poly (v j) m (z l) =
      ∑ i, L i j t * (beta b l * lam i * (Lagrange.nodal univ (0 : Fin 4 → ℂ)).eval (z l) /
          ((z l-lam i) * (Lagrange.nodal univ (0 : Fin 4 → ℂ)).eval (lam i)))
    rw [barycentric (v j) lam hi (z l) (hd l),mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h4 (t : ℂ) : (Lagrange.nodal univ (0 : Fin 4 → ℂ)).eval t=t^4 := by
      simp [Lagrange.eval_nodal]
    rw [h4,h4]
    dsimp only [L,beta]
    field_simp [hn i,hz l,sub_ne_zero.mpr (hd l i)]
  rw [he]
  exact (Matrix.rank_submatrix_le _ _ _).trans_eq (Matrix.rank_transpose _)
#print axioms barycentric
#print axioms at_zero
end
end ResearchVerification.Friedland.RectH2.FourierPoles
