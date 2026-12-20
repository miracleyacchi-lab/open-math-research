import HigherIndependentNoDiscountRoster
import SharedSpineRawPairExactDualCoordinate

namespace RectangularH3.LowDeficit
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal
open Matrix Module

/-- The same two marks in a single raw matrix over the original pair
coordinates. This representation can be formed over the polynomial
ring before evaluation, without choosing a moving quotient basis. -/
def higherRawTwoMark {K : Type} [CommRing K] {a b r : ℕ}
    (x : Fin r → Fin a → K) (y : Fin r → Fin b → K) (s : Bool → Fin r) :
    Matrix (Bool × MarkPairArm a b r) (Fin a × Fin b) K :=
  fun j i => rawPairNormalConstraint x y (s j.1) j.2 i

theorem higher_raw_two_mark_injective_of_quotient {a b r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (s : Bool → Fin r)
    (han : ∀ ell : Dual ℂ (Pair a b ⧸ radialSpan x y),
      (∀ i u v, ell ((radialSpan x y).mkQ (pairD (x (s i)) u (y (s i)) v)) = 0) →
      ell=0) :
    Function.Injective (higherRawTwoMark x y s).mulVec := by
  classical
  let e := rawPairDualCoordinate (K := ℂ) (a := a) (b := b)
  change Function.Injective (higherRawTwoMark x y s).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨φ,rfl⟩ := e.surjective z
  have hh (i : Bool) : (rawPairNormalConstraint x y (s i)).mulVec (e φ)=0 := by
    funext j
    exact congrFun (LinearMap.mem_ker.mp hz) (i,j)
  have read (i : Bool) :=
    (rawPairNormalConstraint_kernel_literal x y (s i) (e φ)).mp (hh i)
  let R := radialSpan x y
  have hR : R ≤ LinearMap.ker φ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [rawPairDualCoordinate_pairing]
    exact (read false).1 j
  let ell := R.liftQ φ hR
  have hell : ell = 0 := han ell (by
    intro i u v
    change φ (pairD (x (s i)) u (y (s i)) v) = 0
    rw [rawPairDualCoordinate_pairing]
    exact (read i).2 u v)
  have hφ : φ = 0 := by
    apply LinearMap.ext
    intro v
    change ell (R.mkQ v) = 0
    exact DFunLike.congr_fun hell (R.mkQ v)
  subst φ
  simp

theorem higher_raw_two_mark_map {K L : Type} [CommRing K] [CommRing L]
    {a b r : ℕ} (x : Fin r → Fin a → K) (y : Fin r → Fin b → K) (s : Bool → Fin r)
    (f : K →+* L) :
    (higherRawTwoMark x y s).map f =
      higherRawTwoMark (fun i h => f (x i h)) (fun i h => f (y i h)) s := by
  ext j i
  exact congrFun (congrFun (rawPairNormalConstraint_map x y (s j.1) f) j.2) i

theorem higher_raw_two_mark_witness {a b r E : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hRoom : 2 + (a-2)*(b-2) ≤ r) (hrE : r+E=a*b) :
    ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (marks : Bool ↪ Fin r),
      finrank ℂ (Pair a b ⧸ radialSpan x y) = E ∧
        Function.Injective (higherRawTwoMark x y marks).mulVec := by
  obtain ⟨x,y,s,hd,h⟩ := higher_no_discount_independent_mark_roster ha hb hRoom hrE
  exact ⟨x,y,s,hd,higher_raw_two_mark_injective_of_quotient x y s h⟩

#print axioms higher_raw_two_mark_witness
#print axioms higher_raw_two_mark_injective_of_quotient
end RectangularH3.LowDeficit
