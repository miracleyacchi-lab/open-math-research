import SmallWideCoreOrderedMatrix151

/-! The local certificates may choose different bases for the same
target quotient. This transports the ordered *actual* equations,
including the diagonal first-factor equation, without identifying
the two point lists of any cross certificate. -/
namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators
open Matrix

variable {S : Type*}
variable {n q R : S → ℕ} {p k : ℕ}

theorem ordered_zero_change_basis220
    (D D' : Blocks149 n q R p) (g h : S)
    (hx : D'.x = D.x) (hy : D'.y = D.y)
    (U : Matrix (Fin (q h)) (Fin (q h)) ℂ)
    (hU : Function.Injective U.mulVec)
    (hF : ∀ i j d, D'.F h i j d = ∑ e, D.F h i j e * U e d)
    (hgood : ∀ B, OrderedCotangent149 D k g h B → B = 0)
    (B' : Fin (R g) → Fin (q h) → ℂ)
    (hB' : OrderedCotangent149 D' k g h B') : B' = 0 := by
  classical
  let B (l : Fin (R g)) : Fin (q h) → ℂ := U.mulVec (B' l)
  have ht (l : Fin (R g)) (e : Fin (q h)) :
      B l e = ∑ d, U e d * B' l d := rfl
  have pair (w : Fin (R g) → ℂ) (v : Fin (q h) → ℂ) :
      (∑ e, (∑ l, w l * B l e) * v e) =
      ∑ d, (∑ l, w l * B' l d) * (∑ e, v e * U e d) := by
    calc
      _ = ∑ e, ∑ l, ∑ d, w l * (U e d * B' l d) * v e := by
        simp only [ht,Finset.mul_sum,Finset.sum_mul]
      _ = ∑ l, ∑ e, ∑ d, w l * (U e d * B' l d) * v e := Finset.sum_comm
      _ = ∑ l, ∑ d, ∑ e, w l * (U e d * B' l d) * v e := by
        apply Finset.sum_congr rfl
        intro l _
        exact Finset.sum_comm
      _ = ∑ d, ∑ l, ∑ e, w l * (U e d * B' l d) * v e := Finset.sum_comm
      _ = _ := by
        simp only [Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro e _
        ring
  have pairSingle (l : Fin (R g)) (v : Fin (q h) → ℂ) :
      (∑ e, B l e * v e) = ∑ d, B' l d * (∑ e, v e * U e d) := by
    simp only [ht,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hB : OrderedCotangent149 D k g h B := by
    rcases hB' with ⟨h0,h1,h2,h3⟩
    simp only [hx,hy] at h0 h1 h2 h3
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi u e
      simp_rw [ht,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro d _
      calc
        ∑ l, (D.x ⟨g,l⟩ i * D.y g l u) * (U e d * B' l d)
            = (∑ l, (D.x ⟨g,l⟩ i * D.y g l u) * B' l d) * U e d := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro l _
              ring
        _ = 0 := by rw [h0 i hi u d,zero_mul]
    · intro i hi u j
      rw [pair]
      simpa only [hF] using h1 i hi u j
    · intro l j
      have loc (d : Fin (q h)) : (∑ i, D.x ⟨g,l⟩ i * D'.F h i j d) =
          ∑ e, (∑ i, D.x ⟨g,l⟩ i * D.F h i j e) * U e d := by
        simp_rw [hF,Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [pairSingle]
      simpa only [loc] using h2 l j
    · intro eq l i
      have loc (d : Fin (q h)) :
          (∑ j : Fin (n g), D.y g l j * D'.F h i (eq ▸ j) d) =
          ∑ e, (∑ j : Fin (n g), D.y g l j * D.F h i (eq ▸ j) e) * U e d := by
        simp_rw [hF,Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [pairSingle]
      simpa only [loc] using h3 eq l i
  have hz := hgood B hB
  funext l
  exact hU ((congrFun hz l).trans (Matrix.mulVec_zero U).symm)

#print axioms ordered_zero_change_basis220
end RectangularH3.FortyEight.SmallWide
