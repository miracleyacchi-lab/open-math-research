import ThirdG7ComposePath1759

namespace RectangularH3.ThirdG9
open MvPolynomial
open scoped BigOperators
variable {K : Type*} [Field K] {m : ℕ} {L : Type*} [Fintype L]

/-- One fixed open chart for the entire given literal pivot tape.
Unlike pointwise denominator selection, its polynomial is chosen
before the specialization; this is the uniform quantifier needed in
the finite chart projection. -/
theorem g7_fixed_path_open
    (d : MvPolynomial (Fin m) K) (pivots : L → Localization.Away d) :
    ∃ a : MvPolynomial (Fin m) K,
      (∀ (t : Fin m → K) (hd : eval t d ≠ 0),
        (∀ i, g7PathEval d t hd (pivots i) ≠ 0) → eval t (d*a) ≠ 0) ∧
      ∀ i, IsUnit ((IsLocalization.Away.awayToAwayRight (S := Localization.Away d)
        (P := Localization.Away (d*a)) d a) (pivots i)) := by
  classical
  choose v hb using (fun i => IsLocalization.surj (Submonoid.powers d) (pivots i))
  let n (i : L) := (v i).1
  let b (i : L) := (v i).2
  have hv (i : L) : pivots i * algebraMap (MvPolynomial (Fin m) K) (Localization.Away d) ↑(b i) =
      algebraMap _ _ (n i) := hb i
  let a := ∏ i, n i
  refine ⟨a,?_,?_⟩
  · intro t hd hp
    have hn (i : L) : eval t (n i) ≠ 0 := by
      have hh := congrArg (g7PathEval d t hd) (hv i)
      rw [map_mul, g7_path_eval_polynomial, g7_path_eval_polynomial] at hh
      have hu := (IsLocalization.map_units (Localization.Away d) (b i)).map (g7PathEval d t hd)
      rw [g7_path_eval_polynomial] at hu
      exact hh ▸ mul_ne_zero (hp i) (isUnit_iff_ne_zero.mp hu)
    rw [map_mul]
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

/-- Extend an entire fixed branch, not a single evaluated point.  Its
new denominator and the next invertible literal pivots are fixed before
the old and new free coordinates are specialized. -/
theorem g7_fixed_path_append {k : ℕ}
    (d : MvPolynomial (Fin m) K)
    (pivots : L → Localization.Away (rename (Fin.castAdd k) d)) :
    let d' := rename (Fin.castAdd k) d
    ∃ a : MvPolynomial (Fin (m+k)) K,
      let g : Localization.Away d' →+* Localization.Away (d'*a) :=
        IsLocalization.Away.awayToAwayRight d' a
      (∀ j, IsUnit (g (pivots j))) ∧
      ∀ (t : Fin m → K) (s : Fin k → K) (hd : eval t d ≠ 0),
        let t' : Fin (m+k) → K := fun i => Fin.addCases t s i
        (∀ j : L, g7PathEval d' t' (by rwa [g7_append_old_parameters]) (pivots j) ≠ 0) →
        ∃ ha : eval t' (d'*a) ≠ 0,
          (∀ x : Localization.Away d,
            g7PathEval (d'*a) t' ha (g (g7AppendPathMap d k x)) = g7PathEval d t hd x) ∧
          ∀ i : Fin k, g7PathEval (d'*a) t' ha
            (g (algebraMap (MvPolynomial (Fin (m+k)) K) (Localization.Away d')
              (X (Fin.natAdd m i)))) = s i := by
  dsimp only
  let d' := rename (Fin.castAdd k) d
  obtain ⟨a,hD,hU⟩ := g7_fixed_path_open d' pivots
  refine ⟨a,hU,?_⟩
  intro t s hd hp
  let t' : Fin (m+k) → K := fun i => Fin.addCases t s i
  have hd' : eval t' d' ≠ 0 := by rwa [g7_append_old_parameters]
  have ha : eval t' (d'*a) ≠ 0 := hD t' hd' hp
  refine ⟨ha,?_,?_⟩
  · intro x
    exact (g7_path_eval_extend d' a t' hd' ha _).trans
      (g7_append_path_specialization d t s hd x)
  · intro i
    exact (g7_path_eval_extend d' a t' hd' ha _).trans
      (g7_append_new_slot_value d t s hd i)

#print axioms g7_fixed_path_open
#print axioms g7_fixed_path_append
end RectangularH3.ThirdG9
