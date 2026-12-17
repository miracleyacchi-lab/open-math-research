import SixOneRosterCycle138
import SixOnePairedEval137

/-! Obtain the witness for the genuine G49A paired evaluation, in both actual
SIX_ONE quotient dimensions. All widths q are handled symbolically. -/
namespace RectangularH3.FirstAxes.SixOne

open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section

theorem sum_splitExp {ell : ℕ} (q : ℕ) (v : Fin ell) :
    (∑ i : Fin ell,splitExp q v i)=ell*q+v.val := by
  let f (i : ℕ) := if i<ell-v.val then q else q+1
  change (∑ i : Fin ell,f i.val)=_
  rw [Fin.sum_univ_eq_sum_range]
  have hp : ell-v.val+v.val=ell := Nat.sub_add_cancel v.isLt.le
  calc
    (∑ i ∈ Finset.range ell,f i) =
        (∑ i ∈ Finset.range (ell-v.val),f i) +
          ∑ i ∈ Finset.range v.val,f (ell-v.val+i) := by
        rw [← Finset.sum_range_add]
        exact congrArg (fun n => ∑ i ∈ Finset.range n,f i) hp.symm
    _ = (∑ _i ∈ Finset.range (ell-v.val),q) +
          ∑ _i ∈ Finset.range v.val,(q+1) := by
        congr 1
        · apply Finset.sum_congr rfl
          intro i h
          exact if_pos (Finset.mem_range.mp h)
        · apply Finset.sum_congr rfl
          intro i _
          exact if_neg (by omega)
    _ = ell*q+v.val := by
        simp [Nat.mul_add]
        rw [← Nat.add_assoc, ← Nat.add_mul,hp]

def ChosenRootRoster {ell : ℕ} [NeZero ell] (v : Fin ell) (q : ℕ) : Prop :=
  ∃ (u : Fin ell → ℂ) (t : Fin (ell*q+v.val) → ℂ)
    (z : Fin (ell*q+v.val) → Fin ell → ℂ) (c : ℂ),
    (∀ i,u i≠0) ∧ Function.Injective t ∧ (∀ i,t i≠0) ∧ c≠0 ∧
      (binH (Equiv.addRight v) u (splitExp q v)).det=C c * ∏ i,(X-C (t i)) ∧
      ExactRootRows (binH (Equiv.addRight v) u (splitExp q v)) t z

theorem roster_of_shift_cycles {ell d k : ℕ} [NeZero ell] (v : Fin ell)
    {q : ℕ} (hq : 0<q) (E : Fin d × Fin k ≃ Fin ell)
    (hE : ∀ ij,E ((Equiv.prodCongrLeft (fun _ => finRotate d)) ij) = (Equiv.addRight v) (E ij)) :
    ChosenRootRoster v q := by
  cases d with
  | zero => exact Fin.elim0 (E.symm 0).1
  | succ n =>
    let r (j : Fin k) : ℝ := (j.val : ℝ)+1
    have hr (j : Fin k) : 0<r j := by
      change 0 < (j.val : ℝ)+1
      positivity
    have hi : Function.Injective r := by
      intro i j h
      apply Fin.ext
      have h' : (i.val : ℝ)=(j.val : ℝ) := add_right_cancel h
      exact_mod_cast h'
    let e := splitExp q v
    have he (i : Fin ell) : 0<e i := by
      change 0 < splitExp q v i
      unfold splitExp
      split <;> omega
    unfold ChosenRootRoster
    exact (sum_splitExp q v) ▸ actual_cycle_roster n E (Equiv.addRight v) hE e he r hr hi

theorem six_one_roster_six (v : Fin 6) {q : ℕ} (hq : 0<q) : ChosenRootRoster v q :=
  roster_of_shift_cycles v hq (exactCycle6 v) (DFunLike.congr_fun (exactCycle6_conj v))

theorem six_one_roster_seven (v : Fin 7) {q : ℕ} (hq : 0<q) : ChosenRootRoster v q :=
  roster_of_shift_cycles v hq (exactCycle7 v) (DFunLike.congr_fun (exactCycle7_conj v))

/-- The chosen rows are exactly the images of the real source-labelled cycles
after evaluation over ℂ. The same roster operates on both bins. -/
theorem six_one_paired_bounds {ell : ℕ} [NeZero ell] (v : Fin ell)
    {q : ℕ} (hq : 0<q) (long : Bool) (hh : long=true → ell≤v.val+v.val)
    (hR : ChosenRootRoster v q) :
    ∃ (u : Fin ell → ℂ) (t : Fin (ell*q+v.val) → ℂ)
      (z : Fin (ell*q+v.val) → Fin ell → ℂ) (c : ℂ),
      (∀ i,u i≠0) ∧ Function.Injective t ∧ (∀ i,t i≠0) ∧ c≠0 ∧
      (binH (Equiv.addRight v) u (splitExp q v)).det=C c * ∏ i,(X-C (t i)) ∧
      ExactRootRows (binH (Equiv.addRight v) u (splitExp q v)) t z ∧
      Nonempty (twoBinKernel v u q long ≃ₗ[ℂ] pairedEvalKernel t z q long) ∧
      Module.finrank ℂ (pairedEvalKernel t z q long) ≤ ell-tailCut v long := by
  obtain ⟨u,t,z,c,hu,ht,ht0,hc,hdet,hrow⟩ := hR
  exact ⟨u,t,z,c,hu,ht,ht0,hc,hdet,hrow,
    paired_eval_H_equiv v u q long t z ht c hc hq hu hdet hrow,
    paired_eval_finrank_le v u q long t z ht c hc hq hu hdet hrow hh⟩

#print axioms sum_splitExp
#print axioms six_one_roster_six
#print axioms six_one_roster_seven
#print axioms six_one_paired_bounds

end
end RectangularH3.FirstAxes.SixOne
