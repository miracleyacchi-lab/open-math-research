import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring

namespace RectangularH3.G29OneTarget

/-- The transport used at receiver g while choosing donor i. Adding only a
combination of the already chosen next-donor columns does not change Fᵢ
(and hence does not change its kernel). No independent raw parameters for
different coordinates are introduced. -/
theorem adjust_columns_preserving_next {F B V Q I J : Type*}
    [Field F] [AddCommGroup B] [Module F B] [AddCommGroup V] [Module F V]
    [AddCommGroup Q] [Module F Q] [Fintype J]
    (P : B →ₗ[F] V) (Qnext : B →ₗ[F] Q) (Yn : J → B)
    (Y : I → B) (want : I → V)
    (hn : ∀ j, Qnext (Yn j) = 0)
    (hs : Function.Surjective (fun w : J → F => P (∑ j, w j • Yn j))) :
    ∃ Y' : I → B, (∀ i, Qnext (Y' i) = Qnext (Y i)) ∧
      (∀ i, P (Y' i) = want i) := by
  classical
  choose w hw using (fun i => hs (want i - P (Y i)))
  refine ⟨fun i => Y i + ∑ j, (w i j) • Yn j, ?_, ?_⟩
  · intro i
    simp [map_sum, hn]
  · intro i
    have eq := hw i
    change P (∑ j, (w i j) • Yn j) = want i - P (Y i) at eq
    rw [map_add, eq, add_comm, sub_add_cancel]

/-- Any chosen retained d coordinates already determine w. This allows a
larger group to omit its evaluation position without introducing a kernel. -/
theorem restriction_away_injective {R J D : Type*} [Semiring R]
    (W : Submodule R (J → R)) (A : Set J) (u : J) (b : D → J)
    (hb : ∀ j, b j ∈ A ∧ b j ≠ u)
    (hbase : Function.Injective (fun w : W => fun j => w.1 (b j))) :
    Function.Injective (fun w : W => fun j : {v : J // v ∈ A ∧ v ≠ u} => w.1 j.1) := by
  intro w₁ w₂ h
  apply hbase
  funext j
  exact congrFun h ⟨b j, hb j⟩

/-- On one group the numerator and denominator share the same nonzero
linear difference, so no limit is invoked at a zero denominator. -/
theorem group_ratio_eq_one {F : Type*} [Field F] {η u v center : F}
    (he : η ≠ 0) (hu : u ≠ v) :
    (η*u-η*v)/(center+η*u-(center+η*v)) = 1 := by
  have h : center+η*u-(center+η*v) = η*(u-v) := by ring
  rw [h, ← mul_sub, div_self (mul_ne_zero he (sub_ne_zero.mpr hu))]

/-- The cross-group displayed ratio already has nonzero denominator at the
zero specialization. Its value is literally zero there, not a 0/0 limit. -/
theorem cross_gate_zero {F : Type*} [Field F] {A B U V α β : F} (hAB : A ≠ B) :
    A+0*U-(B+0*V) ≠ 0 ∧
    (0*α-0*β)/(A+0*U-(B+0*V)) = 0 := by
  simp [hAB, sub_ne_zero]

#print axioms adjust_columns_preserving_next
#print axioms restriction_away_injective
#print axioms group_ratio_eq_one
#print axioms cross_gate_zero
end RectangularH3.G29OneTarget
