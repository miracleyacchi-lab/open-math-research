import OrbitBucket28
import OrbitFixedGrid28
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace RectangularH3.OrbitFixed28
open CyclicMultiBlock24

variable {a b c n s : ℕ}
variable (A : Fin a → Fin n) (B : Fin b → Fin n) (C : Fin c → Fin n)

def free {α : Type*} (v : Fin s → α) : Proto s 0 → α
  | .inl t => v t
  | .inr t => Fin.elim0 t

theorem covers_of_block {F : Type*} [Field F]
    (x : Fin s → Fin a → F) (y : Fin s → Fin b → F) (z : Fin s → Fin c → F)
    (hs : ∀ h, Function.Surjective (block A B C h x y z).mulVec) :
    Covers A B C (free x) (free y) (free z) := by
  intro h T
  obtain ⟨q,hq⟩ := hs h (fun r => T r.val.1 r.val.2.1 r.val.2.2)
  refine ⟨free (fun t i => q (t,.inl i)), free (fun t j => q (t,.inr (.inl j))),
    free (fun t k => q (t,.inr (.inr k))), ?_⟩
  intro i j k he
  have hv : (tangentMatrix x y z).mulVec q (i,j,k) = T i j k :=
    congrFun hq ⟨(i,j,k),he⟩
  rw [tangentMatrix_action] at hv
  rw [← hv]
  simp only [arm, Fintype.sum_sum_type, Fintype.sum_empty, add_zero, free]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem complex_of_independent_blocks [NeZero n]
    (hs : ∀ h, HasBlock A B C s h ℂ) : ComplexSpan a b c (s*n) := by
  obtain ⟨x,y,z,hxyz⟩ := simultaneous_blocks A B C hs
  let r : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hr : IsPrimitiveRoot r n := Complex.isPrimitiveRoot_exp n (NeZero.ne _)
  have hi : Function.Injective (fun d : Fin n => r ^ d.val) := by
    intro d e he
    exact Fin.ext (hr.pow_inj d.isLt e.isLt he)
  apply complexSpan_of_tangent_matrix
    (orbit (powTable r) A (free x) ∘ labelEquiv s n 0)
    (orbit (powTable r) B (free y) ∘ labelEquiv s n 0)
    (orbit (powTable r) C (free z) ∘ labelEquiv s n 0)
  exact orbit_surj (powTable r) (powTable_add hr.pow_eq_one) (tableMap_pow_surj hi)
    A B C Fin.elim0 Fin.elim0 Fin.elim0 (free x) (free y) (free z)
    (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
    (covers_of_block A B C x y z hxyz)

/-- General modular-to-orbit bridge. The independent witnesses may differ
for every weight. In particular p=2 is valid even when 2-1 is not divisible
by n. Fourier realization happens only over the complex numbers. -/
theorem grid_of_independent_blocks [NeZero n] {p : ℕ} [Nontrivial (ZMod p)]
    (hs : ∀ h, HasBlock A B C s h (ZMod p)) : GridSpan a b c (s*n) :=
  grid_of_complex (complex_of_independent_blocks A B C (fun h => lift_block A B C (hs h)))

#print axioms covers_of_block
#print axioms complex_of_independent_blocks
#print axioms grid_of_independent_blocks
end RectangularH3.OrbitFixed28
