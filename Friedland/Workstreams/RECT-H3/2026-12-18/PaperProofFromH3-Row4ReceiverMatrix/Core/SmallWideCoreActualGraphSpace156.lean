import SmallWideCoreActualArc156

namespace RectangularH3.FortyEight.SmallWide
open Matrix
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k : ℕ}

/-- The verified graph array range is exactly the product of the entire
selected Grassmann chart complements; there is no smaller tangent target. -/
theorem core_actual_graphSpace156 (D : Blocks149 n q R p)
    (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (hL : ∀ i : Fin p, i.val < k → L i * markedMatrix156 (flatCore156 (seedCore156 D)) i = 1)
    (W : CoreArray154 n q p) :
    W ∈ LinearMap.range (graphProject154 (markedProject156 D L k)) ↔
      (∀ i : Fin p, i.val < k → ∀ j, (L i).mulVec (W i j) = 0) ∧
      (∀ i : Fin p, k ≤ i.val → ∀ j, W i j = 0) := by
  constructor
  · rintro ⟨U,rfl⟩
    constructor
    · intro i hi j
      have hz : L i * markProjMatrix156 D L i = 0 := by
        unfold markProjMatrix156
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,hL i hi,Matrix.one_mul,sub_self]
      change (L i).mulVec (markedProject156 D L k i (U i j)) = 0
      simp only [markedProject156,if_pos hi,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hz,Matrix.zero_mulVec]
    · intro i hi j
      change markedProject156 D L k i (U i j) = 0
      simp [markedProject156,not_lt.mpr hi]
  · rintro ⟨hYes,hNo⟩
    refine ⟨W,?_⟩
    funext i j
    change markedProject156 D L k i (W i j) = W i j
    by_cases hi : i.val < k
    · simp only [markedProject156,if_pos hi,Matrix.mulVecLin_apply,markProjMatrix156,
        Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,hYes i hi j,Matrix.mulVec_zero,sub_zero]
    · simp [markedProject156,hi,hNo i (Nat.le_of_not_gt hi) j]

#print axioms core_actual_graphSpace156
end
end RectangularH3.FortyEight.SmallWide
