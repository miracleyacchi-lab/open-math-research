import ThirdG7AppendSlots1759
import ThirdG7RationalCentreTransport1759

namespace RectangularH3.ThirdG9
open MvPolynomial
variable {K : Type*} [Field K] {m k : ℕ} {L : Type*} [Fintype L]

/-- One actual path extension: append exactly the next local free slots,
invert every next pivot on the same specialization, and retain both old
values and the newly introduced slot values. The whole new path domain
is a single denominator on Fin (m+k). -/
theorem g7_append_path_and_accept_pivots
    (d : MvPolynomial (Fin m) K) (t : Fin m → K) (s : Fin k → K)
    (hd : eval t d ≠ 0)
    (pivots : L → Localization.Away (rename (Fin.castAdd k) d))
    (hp : ∀ j, g7PathEval (rename (Fin.castAdd k) d) (Fin.addCases t s)
      (by rwa [g7_append_old_parameters]) (pivots j) ≠ 0) :
    let d' := rename (Fin.castAdd k) d
    let t' : Fin (m+k) → K := fun i => Fin.addCases t s i
    ∃ (a : MvPolynomial (Fin (m+k)) K) (ha : eval t' (d'*a) ≠ 0),
      let g : Localization.Away d' →+* Localization.Away (d'*a) :=
        IsLocalization.Away.awayToAwayRight d' a
      (∀ j, IsUnit (g (pivots j))) ∧
      (∀ x : Localization.Away d,
        g7PathEval (d'*a) t' ha (g (g7AppendPathMap d k x)) = g7PathEval d t hd x) ∧
      (∀ i : Fin k, g7PathEval (d'*a) t' ha
        (g (algebraMap (MvPolynomial (Fin (m+k)) K) (Localization.Away d')
          (X (Fin.natAdd m i)))) = s i) := by
  dsimp only
  let d' := rename (Fin.castAdd k) d
  let t' : Fin (m+k) → K := fun i => Fin.addCases t s i
  have hd' : eval t' d' ≠ 0 := by rwa [g7_append_old_parameters]
  obtain ⟨a,ha,hU⟩ := g7_path_common_open d' t' hd' pivots hp
  refine ⟨a,ha,hU,?_,?_⟩
  · intro x
    exact (g7_path_eval_extend d' a t' hd' ha _).trans
      (g7_append_path_specialization d t s hd x)
  · intro i
    exact (g7_path_eval_extend d' a t' hd' ha _).trans
      (g7_append_new_slot_value d t s hd i)

#print axioms g7_append_path_and_accept_pivots
end RectangularH3.ThirdG9
