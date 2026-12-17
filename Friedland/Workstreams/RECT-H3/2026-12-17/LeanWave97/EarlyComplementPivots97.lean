import EarlyFullPivotWitness97

/-! The full-spark property here is on the actual incoming quotient
matrix, on one fixed moment configuration and for *every* chosen
complementary label set. -/
namespace RectangularH3.EarlyTransport46
open Matrix
open Centered.AmbientCharge

theorem moment_complement_minor97 {r b m n : ℕ}
    (x : Fin r → ℂ) (hx : Function.Injective x)
    (own : Fin m ↪ Fin r) (inc : Fin n ↪ Fin r)
    (disj : ∀ i j, own i ≠ inc j) (hm : m ≤ b)
    (F : Matrix (Fin b) (Fin (b-m)) ℂ)
    (hF : Packet.QuotientSplit (labelRows (momentFactors97 x) own) F)
    (selected : Fin (b-m) ↪ Fin n) :
    ((labelRows (momentFactors97 x) inc * F).submatrix selected id).det ≠ 0 := by
  let incoming := selected.trans inc
  have ho := moment_full_pivot_onto97 x hx own incoming (fun i j => disj i (selected j))
    (by omega) F hF
  have he : (labelRows (momentFactors97 x) inc * F).submatrix selected id =
      labelRows (momentFactors97 x) incoming * F := by
    ext i j
    rfl
  rw [he]
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.vecMul_surjective_iff_isUnit.mp ho) |>.ne_zero

theorem moment_projected_spark97 {r b m n : ℕ}
    (x : Fin r → ℂ) (hx : Function.Injective x)
    (own : Fin m ↪ Fin r) (inc : Fin n ↪ Fin r)
    (disj : ∀ i j, own i ≠ inc j) (hm : m ≤ b)
    (F : Matrix (Fin b) (Fin (b-m)) ℂ)
    (hF : Packet.QuotientSplit (labelRows (momentFactors97 x) own) F) :
    Packet.Spark (labelRows (momentFactors97 x) inc * F) :=
  fun k => (Matrix.isUnit_iff_isUnit_det _).mpr
    (Ne.isUnit (moment_complement_minor97 x hx own inc disj hm F hF k))

theorem simultaneous_moment_complement97 {r b c : ℕ} {A : Type*}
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
        vecMul B (labelRows y (inc g) * F g))) ∧
      (∀ g (k : Fin (b-M g) ↪ Fin (N g)),
        ((labelRows y (inc g) * F g).submatrix k id).det ≠ 0) := by
  classical
  let x : Fin r → ℂ := fun i => i.val
  have hx : Function.Injective x := fun i j h => Fin.ext (Nat.cast_injective h)
  choose F hF using fun g => moment_quotient_split97 x hx (own g) (bm g)
  choose H hH using fun g => moment_quotient_split97 x hx (thd g) (ct g)
  exact ⟨momentFactors97 x,momentFactors97 x,F,H,hF,hH,
    fun g => moment_full_pivot_onto97 x hx (own g) (inc g) (disj g) (cap g) (F g) (hF g),
    fun g k => moment_complement_minor97 x hx (own g) (inc g) (disj g) (bm g) (F g) (hF g) k⟩

#print axioms moment_complement_minor97
#print axioms moment_projected_spark97
#print axioms simultaneous_moment_complement97
end RectangularH3.EarlyTransport46
