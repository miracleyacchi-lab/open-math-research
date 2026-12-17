import EarlyMomentPivots97

/-! The full-pivot map uses all original predecessor coefficients, not
the coefficients of a replacement donor of the same dimension. -/
namespace RectangularH3.EarlyTransport46
open Matrix
open Centered.AmbientCharge
open scoped BigOperators

theorem moment_full_pivot_onto97 {r b m n : ℕ}
    (x : Fin r → ℂ) (hx : Function.Injective x)
    (own : Fin m ↪ Fin r) (inc : Fin n ↪ Fin r)
    (disj : ∀ i j, own i ≠ inc j) (cap : b ≤ m+n)
    (F : Matrix (Fin b) (Fin (b-m)) ℂ)
    (hF : Packet.QuotientSplit (labelRows (momentFactors97 x) own) F) :
    Function.Surjective (fun B : Fin n → ℂ =>
      vecMul B (labelRows (momentFactors97 x) inc * F)) := by
  classical
  let y := momentFactors97 (d:=b) x
  let e : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
  let h : Fin m ⊕ Fin n ↪ Fin r :=
    ⟨Sum.elim own inc,by
      rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (own.injective h)
      · exact (disj i j h).elim
      · exact (disj j i h.symm).elim
      · exact congrArg Sum.inr (inc.injective h)⟩
  let both := e.symm.toEmbedding.trans h
  intro u
  obtain ⟨L,hL⟩ := hF.lifted
  obtain ⟨c,hc⟩ := moment_rows_right_onto97 x hx both cap (vecMul u L)
  let A := fun i => c (e (.inl i))
  let B := fun i => c (e (.inr i))
  have hb : vecMul c (labelRows y both) =
      vecMul A (labelRows y own) + vecMul B (labelRows y inc) := by
    rw [vecMul_labelRows,vecMul_labelRows,vecMul_labelRows,←e.sum_comp]
    rw [Fintype.sum_sum_type]
    congr 1
    all_goals
      apply Finset.sum_congr rfl
      intro j _
      simp [both,A,B,h,Function.Embedding.trans,Function.comp_apply]
      rfl
  have hB' := congrArg (fun z => vecMul z F) (hb.symm.trans hc)
  rw [Matrix.add_vecMul,Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,
    hF.killed,Matrix.vecMul_zero, zero_add,
    Matrix.vecMul_vecMul,hL,Matrix.vecMul_one] at hB'
  exact ⟨B,hB'⟩

/-- All owner middle and own-plus-incoming third quotients, and all onto
physical full-pivot maps, are witnessed on the same moment parameters. -/
theorem simultaneous_moment_pivots97 {r b c : ℕ} {A : Type*}
    (M N T : A → ℕ) (own : ∀ g, Fin (M g) ↪ Fin r)
    (inc : ∀ g, Fin (N g) ↪ Fin r) (thd : ∀ g, Fin (T g) ↪ Fin r)
    (disj : ∀ g i j, own g i ≠ inc g j)
    (bm : ∀ g, M g ≤ b) (ct : ∀ g, T g ≤ c) (cap : ∀ g, b ≤ M g+N g) :
    ∃ (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
      (F : ∀ g, Matrix (Fin b) (Fin (b-M g)) ℂ)
      (H : ∀ g, Matrix (Fin c) (Fin (c-T g)) ℂ),
      (∀ g, Packet.QuotientSplit (labelRows y (own g)) (F g)) ∧
      (∀ g, Packet.QuotientSplit (labelRows z (thd g)) (H g)) ∧
      (∀ g, Function.Surjective (fun B : Fin (N g) → ℂ =>
        vecMul B (labelRows y (inc g) * F g))) := by
  classical
  let x : Fin r → ℂ := fun i => i.val
  have hx : Function.Injective x := fun i j h => Fin.ext (Nat.cast_injective h)
  choose F hF using fun g => moment_quotient_split97 x hx (own g) (bm g)
  choose H hH using fun g => moment_quotient_split97 x hx (thd g) (ct g)
  exact ⟨momentFactors97 x,momentFactors97 x,F,H,hF,hH,
    fun g => moment_full_pivot_onto97 x hx (own g) (inc g) (disj g) (cap g) (F g) (hF g)⟩

#print axioms moment_full_pivot_onto97
#print axioms simultaneous_moment_pivots97
end RectangularH3.EarlyTransport46
