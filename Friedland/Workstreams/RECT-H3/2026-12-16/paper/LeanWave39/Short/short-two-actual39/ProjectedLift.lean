import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Rank via a projection and a kernel block

These are exact linear-map interfaces, with no finite-dimensional or matrix
enumeration assumptions. They let a tangent-rank proof work in a projected
target after accounting for the rows that vanish in that projection.
-/

namespace RectangularH3

section Projected

variable {K M N Q P H : Type*} [Semiring K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup Q] [Module K Q] [AddCommGroup P] [Module K P]
  [AddCommGroup H] [Module K H]

/-- Fill a target by first hitting its projection and then hitting the
remaining vector in the projection kernel. The second lift must produce
actual values of the same map, not independent abstract replacement rows. -/
theorem surjective_of_projected_and_kernel
    (F : M →ₗ[K] N) (π : N →ₗ[K] Q)
    (hp : Function.Surjective (π.comp F))
    (hk : ∀ n ∈ LinearMap.ker π, ∃ m, F m = n) :
    Function.Surjective F := by
  intro n
  obtain ⟨m, hm⟩ := hp (π n)
  change π (F m) = π n at hm
  have hd : n - F m ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker, map_sub, hm, sub_self]
  obtain ⟨u, hu⟩ := hk (n - F m) hd
  exact ⟨u + m, by rw [map_add, hu, sub_add_cancel]⟩

/-- A commuting certificate for the kernel block. The ambient target N
never becomes a computed square matrix. The witness D can be rectangular. -/
theorem surjective_of_projected_lift
    (F : M →ₗ[K] N) (π : N →ₗ[K] Q)
    (e : P →ₗ[K] N) (u : H →ₗ[K] M) (D : H →ₗ[K] P)
    (hp : Function.Surjective (π.comp F))
    (he : LinearMap.range e = LinearMap.ker π)
    (hu : F.comp u = e.comp D)
    (hD : Function.Surjective D) :
    Function.Surjective F := by
  refine surjective_of_projected_and_kernel F π hp ?_
  intro n hn
  rw [← he] at hn
  obtain ⟨p, hp⟩ := LinearMap.mem_range.mp hn
  obtain ⟨h, hh⟩ := hD p
  have hcomp := DFunLike.congr_fun hu h
  change F (u h) = e (D h) at hcomp
  exact ⟨u h, by rw [hcomp, hh, hp]⟩

/-- If the projection is onto, the projected and kernel conditions together
are also necessary. -/
theorem surjective_iff_projected_and_kernel
    (F : M →ₗ[K] N) (π : N →ₗ[K] Q) (hπ : Function.Surjective π) :
    Function.Surjective F ↔
      Function.Surjective (π.comp F) ∧
      (∀ n ∈ LinearMap.ker π, ∃ m, F m = n) := by
  constructor
  · intro hF
    exact ⟨hπ.comp hF, fun n _ => hF n⟩
  · rintro ⟨hp, hk⟩
    exact surjective_of_projected_and_kernel F π hp hk

end Projected

section Triangular

variable {K X Y U V : Type*} [Semiring K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Rectangular lower triangular block map. Off-diagonal values are not
needed to certify rank, only to produce preimages. -/
theorem lower_block_surjective (A : X →ₗ[K] U) (B : X →ₗ[K] V) (D : Y →ₗ[K] V)
    (hA : Function.Surjective A) (hD : Function.Surjective D) :
    Function.Surjective (fun x : X × Y => (A x.1, B x.1 + D x.2)) := by
  rintro ⟨u, v⟩
  obtain ⟨x, hx⟩ := hA u
  obtain ⟨y, hy⟩ := hD (v - B x)
  refine ⟨(x,y), Prod.ext hx ?_⟩
  change B x + D y = v
  rw [hy, add_comm, sub_add_cancel]

end Triangular

#print axioms surjective_of_projected_and_kernel
#print axioms surjective_of_projected_lift
#print axioms surjective_iff_projected_and_kernel
#print axioms lower_block_surjective

end RectangularH3
