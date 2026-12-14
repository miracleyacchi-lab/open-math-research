import NearSpectrum
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Separation.Basic

/-! A polynomial nonvanishing condition can be imposed while choosing
a diagonalizable matrix on a line ending at a given shift. -/
namespace ResearchVerification.Friedland.RectH2.Spectral
open Matrix Filter MvPolynomial
open scoped Topology Matrix.Norms.Operator
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]
set_option maxHeartbeats 2000000

theorem good_on_line (a : B → ℂ) (ha : Function.Injective a) (hn : ∀ b,a b≠0)
    (H : Mat B) (P : MvPolynomial Unit ℂ) (hp : P ≠ 0) :
    ∃ z : ℂ, eval (fun _ => z) P ≠ 0 ∧ Good (diagonal a + z • (H-diagonal a)) := by
  let p := uniqueAlgEquiv ℂ Unit P
  have hp' : p ≠ 0 := (map_ne_zero_iff _ (uniqueAlgEquiv ℂ Unit).injective).mpr hp
  have hf : ∀ᶠ z : ℂ in cofinite,eval (fun _ => z) P ≠ 0 := by
    rw [eventually_cofinite]
    apply (Polynomial.finite_setOfPred_isRoot hp').subset
    intro z hz
    change ¬ eval (fun _ => z) P ≠ 0 at hz
    change p.eval₂ (RingHom.id ℂ) z = 0
    rw [show p.eval₂ (RingHom.id ℂ) z = eval (fun _ => z) P from
      eval₂_const_uniqueAlgEquiv]
    exact not_not.mp hz
  let line := fun z : ℂ => diagonal a + z • (H-diagonal a)
  have hc : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto line (𝓝[≠] (0:ℂ)) (𝓝 (diagonal a)) := by
    have h : line 0 = diagonal a := by simp [line]
    exact h ▸ hc.continuousWithinAt (x:=0) (s:={(0:ℂ)}ᶜ)
  exact ((hf.filter_mono (nhdsNE_le_cofinite (0 : ℂ))).and
    (ht.eventually (near_diagonal a ha hn))).exists

theorem spectral_seed (B : Type) [Fintype B] :
    ∃ a : B → ℂ, Function.Injective a ∧ ∀ b,a b ≠ 0 := by
  let e := Fintype.equivFin B
  refine ⟨fun b => ((e b).val.succ : ℂ),?_,?_⟩
  · intro i j h
    exact e.injective (Fin.ext (Nat.succ.inj (Nat.cast_injective (R:=ℂ) h)))
  · intro b
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

#print axioms good_on_line
#print axioms spectral_seed
end
end ResearchVerification.Friedland.RectH2.Spectral
