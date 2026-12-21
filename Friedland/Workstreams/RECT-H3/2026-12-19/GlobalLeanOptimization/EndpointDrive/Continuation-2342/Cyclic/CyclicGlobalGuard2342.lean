import CyclicPhysicalRaw2342
import CyclicEtaGlobalSlots2258

namespace RectangularH3.G29OneTarget
open MvPolynomial
open scoped BigOperators
variable {G : Type*} [DecidableEq G]
variable (A : ∀ i : Fin 25, Fin (M i.val) → G)
variable (center : Fin 25 → G → ℂ) (speed : ∀ i : Fin 25, Fin (M i.val) → ℂ)

noncomputable def cyclicOwnerGuard2342 (i : Fin 25) : MvPolynomial RawCyclic2342 ℂ :=
  etaWholeRosterGuard2258 (fun _ : Unit => A i) (fun _ => center i)
    (fun _ => speed i) eta2342

noncomputable def cyclicLegalGuard2342 : MvPolynomial RawCyclic2342 ℂ :=
  MvPolynomial.X theta2342 * MvPolynomial.X eps2342 * ∏ i : Fin 25, cyclicOwnerGuard2342 A center speed i

theorem cyclic_legal_guard_ne2342 (hc : ∀ i, Function.Injective (center i)) :
    cyclicLegalGuard2342 A center speed ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => eta_whole_roster_guard_ne2258
    (fun _ : Unit => A i) (fun _ => center i) (fun _ => speed i) eta2342 (fun _ => hc i))

theorem cyclic_legal_eval2342 (t : RawCyclic2342 → ℂ)
    (hs : ∀ i, Function.Injective (speed i))
    (hg : eval t (cyclicLegalGuard2342 A center speed) ≠ 0) :
    t theta2342 ≠ 0 ∧ t eps2342 ≠ 0 ∧ t eta2342 ≠ 0 ∧
      (∀ i u, eval t (etaProduct2258 (A i) (center i) (speed i) eta2342 u) ≠ 0) ∧
      ∀ i, Function.Injective (slope2258 (A i) (center i) (speed i) (t eta2342)) := by
  simp only [cyclicLegalGuard2342, map_mul, eval_X, map_prod] at hg
  have he := left_ne_zero_of_mul hg
  have ho (i : Fin 25) := eta_valid_slopes_of_roster_guard2258
    (fun _ : Unit => A i) (fun _ => center i) (fun _ => speed i) eta2342 t
    (fun _ => hs i)
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hg) i (Finset.mem_univ i))
  exact ⟨left_ne_zero_of_mul he, right_ne_zero_of_mul he, (ho 0).1,
    fun i u => (ho i).2.1 () u, fun i => (ho i).2.2 ()⟩

#print axioms cyclic_legal_guard_ne2342
#print axioms cyclic_legal_eval2342
end RectangularH3.G29OneTarget
