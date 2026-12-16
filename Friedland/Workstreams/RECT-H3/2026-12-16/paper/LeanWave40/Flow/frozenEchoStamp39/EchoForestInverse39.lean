import ModularLift

/-! One inverse suffices for all boundary responses. The matrix is
square only after appending one auxiliary row at a designated index.
Every actual response may replace that row if its modular pairing
with the designated inverse column is nonzero. -/
namespace RectangularH3.Wide29.Forest39
open Matrix
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J] {p : ℕ} [Fact p.Prime]
    {F : Type} [Field F]

def applyRow (r : J → ℤ) (x : J → F) := ∑ i, (r i : F)*x i

def replace (M : Matrix J J ℤ) (r : J) (y : J → ℤ) : Matrix J J ℤ :=
  fun i => if i=r then y else M i

theorem only_column {U V : Matrix J J F} (h : V*U=1)
    (r : J) (x : J → F) (clear : ∀ i, i≠r → U.mulVec x i=0) (i : J) :
    x i=V i r*U.mulVec x r := by
  calc
    _ = (V*U).mulVec x i := by rw [h,Matrix.one_mulVec]
    _ = ∑ k, V i k*U.mulVec x k := by rw [←Matrix.mulVec_mulVec];rfl
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
      intro k _ ne
      rw [clear k ne,mul_zero]

theorem replaced {M : Matrix J J ℤ} {V : Matrix J J (ZMod p)}
    (h : V*M.map (Int.castRingHom (ZMod p))=1) {r : J} {y : J → ℤ}
    (obs : applyRow y (fun k => V k r)≠0) :
    Function.Injective ((replace M r y).map (Int.castRingHom (ZMod p))).mulVec := by
  let U := M.map (Int.castRingHom (ZMod p))
  have zero (x : J → ZMod p)
      (h₀ : ((replace M r y).map (Int.castRingHom (ZMod p))).mulVec x=0) : x=0 := by
    have clear (i : J) (ni : i≠r) : U.mulVec x i=0 := by
      have z := congrFun h₀ i
      simpa only [Matrix.mulVec,dotProduct,Matrix.map_apply,replace,if_neg ni,U,Pi.zero_apply] using z
    have core : applyRow y x=0 := by
      have z := congrFun h₀ r
      simpa only [Matrix.mulVec,dotProduct,Matrix.map_apply,replace,if_true,
        applyRow,Int.coe_castRingHom,Pi.zero_apply] using z
    have g (i : J) : x i=V i r*U.mulVec x r := only_column h r x clear i
    have t : applyRow y (fun k => V k r)*U.mulVec x r=0 := by
      unfold applyRow at *
      rw [Finset.sum_mul]
      refine Eq.trans ?_ core
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc,←g i]
    have u := (mul_eq_zero.mp t).resolve_left obs
    funext i
    rw [g,u,mul_zero]
    rfl
  intro x y e
  exact sub_eq_zero.mp (zero (x-y) (by rw [Matrix.mulVec_sub,e,sub_self]))

theorem discharge [CharZero F] {M : Matrix J J ℤ} {V : Matrix J J (ZMod p)}
    (h : V*M.map (Int.castRingHom (ZMod p))=1) {r : J} {y : J → ℤ}
    (obs : applyRow y (fun k => V k r)≠0)
    (x : J → F) (clear : ∀ i, i≠r → applyRow (M i) x=0)
    (test : applyRow y x=0) : x=0 := by
  have sur := int_square_surjective_of_mod_injective (F:=F) (replace M r y) (replaced h obs)
  apply (Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp sur))
  rw [Matrix.mulVec_zero]
  funext i
  change applyRow (replace M r y i) x=0
  unfold replace
  by_cases e : i=r
  · rw [if_pos e];exact test
  rw [if_neg e];exact clear i e

#print axioms only_column
#print axioms replaced
#print axioms discharge
end
end RectangularH3.Wide29.Forest39
