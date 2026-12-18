import PairedSeatAssembly187

/-! Multiplying every row and its symbol by a polynomial guard
converts chart-conditional physical origins to the unconditional
physical-seat interface. Rank is retained by intersecting nonzero
polynomials, not by imposing the guard on the modular witness. -/
namespace RectangularH3.SmallWide.Paired186

open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
noncomputable section

variable {a b c r : ℕ} {M : Fin a → ℕ} {g : Fin a}

def physicalSeat_clear_guard194
    (R : (Σ i, Fin (M i)) ≃ Fin r) (next : Equiv.Perm (Fin a)) (D : SplitAddress a r)
    (F : MidFrames b M) (mark : Fin (b-M g) → Fin r)
    (A : Matrix (Fin (b-M g)) (Fin (b-M g)) (MvPolynomial (RawVar r b) ℂ))
    (Y : (RawVar r b → ℂ) → Fin (b-M g) → Coords b)
    (Q : MvPolynomial (RawVar r b) ℂ) (hQ : Q ≠ 0)
    (rank : ∃ x : RawVar r b → ℂ, Function.Surjective ((A.map (eval x)).mulVec))
    (project : ∀ x, ChartsAt R next F x → ∀ j,
      vecMul (Y x j) (middleChart R F x g) = (A.map (eval x)).col j)
    (origin : ∀ (x : RawVar r b → ℂ) (z : ListOf r c), ChartsAt R next F x →
      eval x Q ≠ 0 → ∀ j, box (axis g) (Y x j) (z (mark j)) ∈ sameRaw R next D (middleRaw x) z) :
    PhysicalMiddleSeat (c:=c) R next D F g mark where
  matrix := Q • A
  rows := fun x j => eval x Q • Y x j
  rank := by
    have hA : A.det ≠ 0 := by
      obtain ⟨x,hx⟩ := rank
      have hu := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp hx)
      intro hz
      apply hu.ne_zero
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hz, map_zero]
    have hQA : (Q • A).det ≠ 0 := by
      rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hQ) hA
    obtain ⟨x,hx⟩ : ∃ x : RawVar r b → ℂ, eval x (Q • A).det ≠ 0 := by
      by_contra! hz
      apply hQA
      exact MvPolynomial.funext fun p => by rw [hz, map_zero]
    refine ⟨x, Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr ?_)⟩
    apply Ne.isUnit
    rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  project := by
    intro x hx j
    rw [Matrix.smul_vecMul, project x hx j]
    ext i
    change eval x Q * eval x (A i j) = eval x (Q * A i j)
    exact (map_mul (eval x) _ _).symm
  origin := by
    intro x z hx j
    have hs : box (axis g) (eval x Q • Y x j) (z (mark j)) =
        eval x Q • box (axis g) (Y x j) (z (mark j)) := by
      funext i
      simp only [box, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hs]
    by_cases h : eval x Q = 0
    · rw [h,zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (origin x z hx h j)

#print axioms physicalSeat_clear_guard194
end
end RectangularH3.SmallWide.Paired186
