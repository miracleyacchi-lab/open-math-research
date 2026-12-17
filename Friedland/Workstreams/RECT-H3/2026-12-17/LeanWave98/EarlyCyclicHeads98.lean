import EarlyFixedMomentExterior98
import EarlyGenuineMixedSlots97
import PacketReceiver

/-! On the same actual cyclic plan, the literal owner arms, the whole
incoming full-pivot slice, and the exterior ordinary rows persist for
every raw third-axis tuple. No quotient on the third axis is needed. -/
namespace RectangularH3.EarlyTransport46
open Packet Matrix
open Centered.AmbientCharge

theorem axis_eq_single98 {a : ℕ} (g : Fin a) :
    axis g = (Pi.single g 1 : Coords a) := by
  funext j
  by_cases h : g = j
  · subst j
    simp [axis]
  · simp [axis,h]

set_option linter.style.haveILetI false in
theorem cyclic_front_heads98 {a b c r : ℕ} {M : Fin a → ℕ}
    (roster : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (y : ListOf r b) (z : ListOf r c)
    (s : Fin r → ℂ) (hs : Function.Injective s)
    (F : ∀ g, Matrix (Fin b) (Fin (b-M g)) ℂ)
    (hF : ∀ g, QuotientSplit (labelRows y (cyclicPivotLabel97 roster g)) (F g))
    (honto : ∀ g, Function.Surjective (fun B : Fin (M (next.symm g)) → ℂ =>
      vecMul B (labelRows y (cyclicPivotLabel97 roster (next.symm g)) * F g))) :
    letI : Fintype (CyclicPivotIndex97 M) := inferInstanceAs
      (Fintype (Σ g : Fin a, Fin (M g) × Fin (M g)))
    let A := front (cyclicPivotFirst97 roster) y z (cyclicPivotFull97 roster next) s
      (cyclicPivotPlan97 roster next s hs)
    (∀ g i w, box (axis g) (y (cyclicPivotLabel97 roster g i)) w ∈ A) ∧
    (∀ g i v, box (axis g) v (z (cyclicThirdLabel97 roster next g i)) ∈ A) ∧
    (∀ g j, box (axis g) (y j) (z j) ∈ A) := by
  letI : Fintype (CyclicPivotIndex97 M) := inferInstanceAs
    (Fintype (Σ g : Fin a, Fin (M g) × Fin (M g)))
  let x := cyclicPivotFirst97 roster
  let f := cyclicPivotFull97 roster next
  let p := cyclicPivotPlan97 roster next s hs
  let A := front x y z f s p
  have hown (g : Fin a) (i : Fin (M g)) : x (cyclicPivotLabel97 roster g i) = axis g := by
    change Pi.single (roster.symm (roster ⟨g,i⟩)).1 1 = axis g
    rw [roster.symm_apply_apply,axis_eq_single98]
  have hone (g : Fin a) (i : Fin (M (next.symm g))) :
      f (cyclicPivotLabel97 roster (next.symm g) i) = axis g := by
    change Pi.single (next (roster.symm (roster ⟨next.symm g,i⟩)).1) 1 = axis g
    rw [roster.symm_apply_apply,next.apply_symm_apply,axis_eq_single98]
  refine ⟨?_,?_,?_⟩
  · intro g i w
    rw [←hown g i]
    exact (le_sup_left : tangentRows x y z ≤ A) (last_mem x y z _ w)
  · intro g i v
    let q := (finSumFinEquiv (m:=M g) (n:=M (next.symm g))).symm i
    have hq : cyclicThirdLabel97 roster next g i =
        Sum.elim (cyclicPivotLabel97 roster g) (cyclicPivotLabel97 roster (next.symm g)) q := rfl
    rw [hq]
    cases q with
    | inl j =>
      change box (axis g) v (z (cyclicPivotLabel97 roster g j)) ∈ A
      rw [←hown g j]
      exact (le_sup_left : tangentRows x y z ≤ A) (middle_mem x y z _ v)
    | inr j =>
      rw [axis_eq_single98]
      exact incoming_arm_of_onto x y z f s p g (cyclicPivotLabel97 roster (next.symm g) j)
        (cyclicPivotLabel97 roster g) (fun i => (hown g i).trans (axis_eq_single98 g))
        (fun k => ⟨next.symm g,j,k⟩) (fun _ => rfl)
        ((hone g j).trans (axis_eq_single98 g)) (F g) (hF g) (honto g) v
  · intro g j
    exact (le_sup_left : tangentRows x y z ≤ A) (first_mem x y z j (axis g))

set_option linter.style.haveILetI false in
theorem cyclic_mixed_heads98 {a b c r : ℕ} {M : Fin a → ℕ}
    (roster : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (y : ListOf r b) (z : ListOf r c)
    (s d : Fin r → ℂ) (hs : Function.Injective s)
    (order : Fin r → ℕ) (hord : Function.Injective order) (Vp Vq : ListOf r a)
    (F : ∀ g, Matrix (Fin b) (Fin (b-M g)) ℂ)
    (hF : ∀ g, QuotientSplit (labelRows y (cyclicPivotLabel97 roster g)) (F g))
    (honto : ∀ g, Function.Surjective (fun B : Fin (M (next.symm g)) → ℂ =>
      vecMul B (labelRows y (cyclicPivotLabel97 roster (next.symm g)) * F g))) :
    let A := mixedCore (cyclicPivotFirst97 roster) y z (cyclicPivotFull97 roster next)
      d order Vp Vq
    (∀ g i w, box (axis g) (y (cyclicPivotLabel97 roster g i)) w ∈ A) ∧
    (∀ g i v, box (axis g) v (z (cyclicThirdLabel97 roster next g i)) ∈ A) ∧
    (∀ g j, box (axis g) (y j) (z j) ∈ A) := by
  letI : Fintype (CyclicPivotIndex97 M) := inferInstanceAs
    (Fintype (Σ g : Fin a, Fin (M g) × Fin (M g)))
  obtain ⟨hown,htop,hord'⟩ := cyclic_front_heads98 roster next y z s hs F hF honto
  have hh := genuine_front_mixed_core97 (cyclicPivotFirst97 roster) y z
    (cyclicPivotFull97 roster next) s d order Vp Vq hord (cyclicPivotPlan97 roster next s hs)
  exact ⟨fun g i w => hh (hown g i w),fun g i v => hh (htop g i v),fun g j => hh (hord' g j)⟩

#print axioms cyclic_front_heads98
#print axioms cyclic_mixed_heads98
end RectangularH3.EarlyTransport46
