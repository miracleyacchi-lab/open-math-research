import ThirdG7RationalPivotDomain1552
import Mathlib.Algebra.MvPolynomial.Eval

namespace RectangularH3.ThirdG9
open MvPolynomial
open scoped BigOperators
variable {K : Type*} [Field K] {m : ℕ} {L : Type*} [Fintype L]

noncomputable def g7PathEval (d : MvPolynomial (Fin m) K) (t : Fin m → K)
    (h : eval t d ≠ 0) : Localization.Away d →ₐ[K] K :=
  IsLocalization.Away.liftAlgHom d (f := aeval t) (isUnit_iff_ne_zero.mpr h)

theorem g7_path_eval_polynomial (d n : MvPolynomial (Fin m) K) (t : Fin m → K)
    (h : eval t d ≠ 0) :
    g7PathEval d t h (algebraMap _ _ n) = eval t n :=
  IsLocalization.Away.lift_eq d (isUnit_iff_ne_zero.mpr h) n

/-- Preserve one original evaluation point while admitting all the next
G7 path pivots into a single localization. No extra parameter is allocated. -/
theorem g7_path_common_open
    (d : MvPolynomial (Fin m) K) (t : Fin m → K) (hd : eval t d ≠ 0)
    (pivots : L → Localization.Away d)
    (hp : ∀ i, g7PathEval d t hd (pivots i) ≠ 0) :
    ∃ a : MvPolynomial (Fin m) K,
      eval t (d*a) ≠ 0 ∧
      ∀ i, IsUnit ((IsLocalization.Away.awayToAwayRight (S := Localization.Away d)
        (P := Localization.Away (d*a)) d a) (pivots i)) := by
  classical
  choose v hb using (fun i => IsLocalization.surj (Submonoid.powers d) (pivots i))
  let n (i : L) := (v i).1
  let b (i : L) := (v i).2
  have hv (i : L) : pivots i * algebraMap (MvPolynomial (Fin m) K) (Localization.Away d) ↑(b i) =
      algebraMap _ _ (n i) := hb i
  let a := ∏ i, n i
  have hn (i : L) : eval t (n i) ≠ 0 := by
    have hh := congrArg (g7PathEval d t hd) (hv i)
    rw [map_mul, g7_path_eval_polynomial, g7_path_eval_polynomial] at hh
    have hu := (IsLocalization.map_units (Localization.Away d) (b i)).map (g7PathEval d t hd)
    rw [g7_path_eval_polynomial] at hu
    exact hh ▸ mul_ne_zero (hp i) (isUnit_iff_ne_zero.mp hu)
  refine ⟨a,?_,?_⟩
  · rw [map_mul]
    exact mul_ne_zero hd (by
      dsimp [a]
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hn i)
  · let g : Localization.Away d →+* Localization.Away (d*a) :=
      IsLocalization.Away.awayToAwayRight d a
    intro i
    have hg (s : MvPolynomial (Fin m) K) :
        g (algebraMap (MvPolynomial (Fin m) K) (Localization.Away d) s) =
          algebraMap _ (Localization.Away (d*a)) s :=
      IsLocalization.Away.awayToAwayRight_eq d a s
    have hdvd : n i ∣ d*a := dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) d
    have hu : IsUnit (algebraMap _ (Localization.Away (d*a)) (n i)) :=
      IsLocalization.Away.isUnit_of_dvd (d*a) hdvd
    have hh := congrArg g (hv i)
    rw [map_mul,hg,hg] at hh
    exact (Commute.all _ _).isUnit_mul_iff.mp (hh.symm ▸ hu) |>.1

#print axioms g7_path_common_open
end RectangularH3.ThirdG9
