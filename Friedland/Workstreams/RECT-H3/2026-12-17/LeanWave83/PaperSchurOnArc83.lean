import PaperSchurConstantRank83
import PaperFullKernelArc83
import Mathlib.Algebra.Polynomial.Roots

/-! The actual rank bound along the arc gives the cleared Schur identities
as polynomial equations, including at the bad parameters themselves. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Polynomial
variable {K P F R J : Type*} [Field K] [Infinite K] [Fintype P] [DecidableEq P]
    [Fintype F] [Fintype R]

theorem schur_for_rank_arc83 (A : Matrix P P K[X]) (B : Matrix P F K[X])
    (C₁ : Matrix R P K[X]) (D : Matrix R F K[X])
    (hA : A.det ≠ 0)
    (hr : ∀ t : K, (A.det).eval t ≠ 0 →
      finrank K (LinearMap.range (blockMap83 (A.map (evalRingHom t))
        (B.map (evalRingHom t)) (C₁.map (evalRingHom t)) (D.map (evalRingHom t)))) ≤
          Fintype.card P) :
    A.det • D = C₁*A.adjugate*B := by
  apply Matrix.ext
  intro i j
  let p := (A.det • D) i j - (C₁*A.adjugate*B) i j
  have he : A.det * p = 0 := by
    apply Polynomial.zero_of_eval_zero
    intro t
    by_cases h : A.det.eval t = 0
    · rw [eval_mul,h,zero_mul]
    · let φ := evalRingHom t
      have hd : (A.map φ).det ≠ 0 := fun hx => h ((φ.map_det A).trans hx)
      have hm := constantRank_schur83 (A.map φ) (B.map φ) (C₁.map φ) (D.map φ) hd (hr t h)
      have hl : (A.det • D).map φ = (A.map φ).det • D.map φ := by
        apply Matrix.ext
        intro a b
        change φ (A.det * D a b) = (A.map φ).det * φ (D a b)
        rw [map_mul,φ.map_det]
        rfl
      have haj : A.adjugate.map φ = (A.map φ).adjugate := φ.map_adjugate A
      have hh : (A.det • D).map φ = (C₁*A.adjugate*B).map φ := by
        rw [hl,Matrix.map_mul,Matrix.map_mul,haj]
        exact hm
      have hp : p.eval t = 0 := by
        change φ ((A.det • D) i j - (C₁*A.adjugate*B) i j) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr (congrArg (fun M : Matrix R F K => M i j) hh)
      rw [eval_mul,hp,mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hA)

theorem realize_constant_rank_arc83 (A : Matrix P P K[X]) (B : Matrix P F K[X])
    (C₁ : Matrix R P K[X]) (D : Matrix R F K[X])
    (hA : (jet0Mat83 A).det ≠ 0)
    (hr : ∀ t : K, (A.det).eval t ≠ 0 →
      finrank K (LinearMap.range (blockMap83 (A.map (evalRingHom t))
        (B.map (evalRingHom t)) (C₁.map (evalRingHom t)) (D.map (evalRingHom t)))) ≤
          Fintype.card P)
    (p₀ p₁ : Matrix P J K) (q₀ q₁ : Matrix F J K)
    (h0 : jet0Mat83 A*p₀ + jet0Mat83 B*q₀ = 0)
    (h1 : jet1Mat83 A*p₀ + jet0Mat83 A*p₁ +
        (jet1Mat83 B*q₀ + jet0Mat83 B*q₁) = 0) :
    ∃ p : Matrix P J K[X], ∃ q : Matrix F J K[X],
      A*p+B*q=0 ∧ C₁*p+D*q=0 ∧ jet0Mat83 p=p₀ ∧ jet1Mat83 p=p₁ ∧
      jet0Mat83 q=q₀ ∧ jet1Mat83 q=q₁ := by
  have hn : A.det ≠ 0 := by
    intro hz
    apply hA
    calc
      _ = (evalRingHom (0:K)) A.det := ((evalRingHom (0:K)).map_det A).symm
      _ = _ := by rw [hz,map_zero]
  exact full_arc_realizes83 A B C₁ D hA (schur_for_rank_arc83 A B C₁ D hn hr)
    p₀ p₁ q₀ q₁ h0 h1

#print axioms realize_constant_rank_arc83
end RectangularH3.Paper
