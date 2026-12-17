import PaperPivotArc83
import Mathlib.Data.Fintype.Sum

/-! Polynomial moving constraints (including quadratic products of affine
factors) admit a prescribed compatible covector jet when their physical
pivot stays invertible at the initial point. The equations hold identically. -/
namespace RectangularH3.Paper
open Matrix Polynomial
open scoped Polynomial Matrix
variable {K P F E : Type*} [Field K] [Fintype P] [DecidableEq P]
  [Fintype F] [Fintype E]

theorem moving_covector92 (A : Matrix P P K[X]) (B : Matrix P F K[X])
    (e : P ⊕ F ≃ E) (hA : (jet0Mat83 A).det ≠ 0)
    (p₀ p₁ : Matrix P Unit K) (q₀ q₁ : Matrix F Unit K)
    (h0 : jet0Mat83 A*p₀+jet0Mat83 B*q₀=0)
    (h1 : jet1Mat83 A*p₀+jet0Mat83 A*p₁+(jet1Mat83 B*q₀+jet0Mat83 B*q₁)=0) :
    ∃ s : E → K[X],
      (∀ t : K, ((Matrix.of (fun i j => Sum.elim (fun k => A i k) (fun k => B i k)
        (e.symm j)) : Matrix P E K[X]).map (evalRingHom t)) *ᵥ
          (fun j => (s j).eval t) = 0) ∧
      (∀ j, (s j).eval 0 = Sum.elim (fun k => p₀ k ()) (fun k => q₀ k ()) (e.symm j)) ∧
      (∀ j, (s j).derivative.eval 0 = Sum.elim (fun k => p₁ k ()) (fun k => q₁ k ()) (e.symm j)) := by
  obtain ⟨p,q,h,hp0,hp1,hq0,hq1⟩ := pivot_arc_realizes83 A B hA p₀ p₁ q₀ q₁ h0 h1
  let s := fun j => Sum.elim (fun k => p k ()) (fun k => q k ()) (e.symm j)
  refine ⟨s,?_,?_,?_⟩
  · intro t
    have hP := congrArg (fun M : Matrix P Unit K[X] => M.map (evalRingHom t)) h
    have he : (A * p + B * q).map (evalRingHom t) =
        A.map (evalRingHom t) * p.map (evalRingHom t) +
        B.map (evalRingHom t) * q.map (evalRingHom t) := by
      ext i j
      change (evalRingHom t) ((A*p) i j + (B*q) i j) = _
      rw [map_add]
      congr 1
      · exact congrArg (fun M : Matrix P Unit K => M i j)
          (Matrix.map_mul (f:=evalRingHom t) (L:=A) (M:=p))
      · exact congrArg (fun M : Matrix P Unit K => M i j)
          (Matrix.map_mul (f:=evalRingHom t) (L:=B) (M:=q))
    rw [he] at hP
    funext i
    have hi := congrArg (fun M : Matrix P Unit K => M i ()) hP
    change (∑ j, (Sum.elim (fun k => A i k) (fun k => B i k) (e.symm j)).eval t *
      (s j).eval t) = 0
    rw [← e.sum_comp]
    simpa [s,Fintype.sum_sum_type,Matrix.mul_apply] using hi
  · intro j
    change (Sum.elim (fun k => p k ()) (fun k => q k ()) (e.symm j)).eval 0 = _
    cases e.symm j with
    | inl i => exact congrArg (fun M : Matrix P Unit K => M i ()) hp0
    | inr i => exact congrArg (fun M : Matrix F Unit K => M i ()) hq0
  · intro j
    change (Sum.elim (fun k => p k ()) (fun k => q k ()) (e.symm j)).derivative.eval 0 = _
    cases e.symm j with
    | inl i => exact congrArg (fun M : Matrix P Unit K => M i ()) hp1
    | inr i => exact congrArg (fun M : Matrix F Unit K => M i ()) hq1

#print axioms moving_covector92
end RectangularH3.Paper
