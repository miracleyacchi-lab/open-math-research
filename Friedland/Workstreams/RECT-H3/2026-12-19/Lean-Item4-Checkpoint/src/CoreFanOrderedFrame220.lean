import CoreFanOrderedBasis220

/-! Move an ordered test from a local kernel frame to the common, actual
target frame. A mere matching dimension does not suffice: the two bases
must describe the same kernel in the same physical coordinates. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix
variable {S : Type*}
variable {n q R : S → ℕ} {p k : ℕ}

def orderedFrame220 (D : Blocks149 n q R p) (h : S) :
    Matrix (Fin p × Fin (n h)) (Fin (q h)) ℂ :=
  fun ij d => D.F h ij.1 ij.2 d

theorem ordered_zero_context_frame220
    (D D' : Blocks149 n q R p) (g h : S)
    (hx : D'.x = D.x) (hy : D'.y = D.y)
    (hr : (orderedFrame220 D' h).mulVecLin.range ≤ (orderedFrame220 D h).mulVecLin.range)
    (hF' : Function.Injective (orderedFrame220 D' h).mulVec)
    (hgood : ∀ B, OrderedCotangent149 D k g h B → B = 0)
    (B' : Fin (R g) → Fin (q h) → ℂ)
    (hB' : OrderedCotangent149 D' k g h B') : B' = 0 := by
  classical
  let F := orderedFrame220 D h
  let F' := orderedFrame220 D' h
  have hc (d : Fin (q h)) : F'.col d ∈ F.mulVecLin.range := by
    apply hr
    refine ⟨Pi.single d 1, ?_⟩
    change F'.mulVec (Pi.single d 1) = F'.col d
    exact Matrix.mulVec_single_one F' d
  choose u hu using fun d => LinearMap.mem_range.mp (hc d)
  let U : Matrix (Fin (q h)) (Fin (q h)) ℂ := fun e d => u d e
  have hmul : F * U = F' := by
    ext ij d
    exact congrFun (hu d) ij
  have hU : Function.Injective U.mulVec := by
    intro v w he
    apply hF'
    have hv := congrArg F.mulVec he
    change F.mulVec (U.mulVec v) = F.mulVec (U.mulVec w) at hv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul] at hv
    exact hv
  apply ordered_zero_change_basis220 D D' g h hx hy U hU _ hgood B' hB'
  intro i j d
  exact (congrFun (congrFun hmul (i,j)) d).symm

#print axioms ordered_zero_context_frame220
end RectangularH3.FortyEight.SmallWide
