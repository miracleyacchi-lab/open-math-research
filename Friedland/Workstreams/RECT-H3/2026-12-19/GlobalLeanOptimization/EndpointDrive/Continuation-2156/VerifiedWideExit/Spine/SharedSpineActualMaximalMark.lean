import SharedSpineActualNormalRows
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Nat.Find

namespace RectangularH3.SharedSpine.Literal
open Matrix Polynomial

/-- Exactly the same three-arm equations over the scalar field, not
a compressed or independently sampled matrix. -/
noncomputable def originalNormalMatrix {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) :
    Matrix (RawArm a b c r) (RawIndex a b c) ℂ :=
  fun (s,o) (i,j,k) =>
    match o with
    | .inl h => if h = i then y s j*z s k else 0
    | .inr (.inl h) => if h = j then x s i*z s k else 0
    | .inr (.inr h) => if h = k then x s i*y s j else 0

theorem originalNormal_eval {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ[X]) (y : Fin r → Fin b → ℂ[X])
    (z : Fin r → Fin c → ℂ[X]) (t : ℂ) :
    (actualNormalRows x y z).map (evalRingHom t) =
      originalNormalMatrix (fun s i => (x s i).eval t)
        (fun s j => (y s j).eval t) (fun s k => (z s k).eval t) := by
  ext ⟨s,o⟩ ⟨i,j,k⟩
  rcases o with h | h | h
  · by_cases hh : h = i <;> simp [actualNormalRows, originalNormalMatrix, hh]
  · by_cases hh : h = j <;> simp [actualNormalRows, originalNormalMatrix, hh]
  · by_cases hh : h = k <;> simp [actualNormalRows, originalNormalMatrix, hh]

/-- The rank bound needed on every one-mark line comes from one
unconditional maximum over all original marked configurations, so it
is not another hypothesis on the curve's samples. -/
theorem original_maximal_mark_and_all_pencils (a b c r : ℕ) :
    ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ),
      (∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ), (originalNormalMatrix x' y' z').rank ≤ (originalNormalMatrix x y z).rank) ∧
      ∀ (s : Fin r) (η : Vel a b) (ζ : Fin c → ℂ) (t : ℂ),
        ((actualNormalRows (oneLabelPencil x s η.1) (oneLabelPencil y s η.2)
          (oneLabelPencil z s ζ)).map (evalRingHom t)).rank ≤ (originalNormalMatrix x y z).rank := by
  classical
  let P (k : ℕ) : Prop :=
    ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ),
      (originalNormalMatrix x y z).rank = k
  let n := Fintype.card (RawIndex a b c)
  let k₀ := (originalNormalMatrix (0 : Fin r → Fin a → ℂ)
    (0 : Fin r → Fin b → ℂ) (0 : Fin r → Fin c → ℂ)).rank
  have hn : k₀ ≤ n := Matrix.rank_le_card_width _
  have hP : P k₀ := ⟨0,0,0,rfl⟩
  obtain ⟨x,y,z,hk⟩ := Nat.findGreatest_spec (P := P) hn hP
  have hmax (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ) :
      (originalNormalMatrix x' y' z').rank ≤ (originalNormalMatrix x y z).rank := by
    rw [hk]
    exact Nat.le_findGreatest (P := P) (Matrix.rank_le_card_width _) ⟨x',y',z',rfl⟩
  refine ⟨x,y,z,hmax,?_⟩
  intro s η ζ t
  rw [originalNormal_eval]
  exact hmax _ _ _

#print axioms original_maximal_mark_and_all_pencils
end RectangularH3.SharedSpine.Literal
