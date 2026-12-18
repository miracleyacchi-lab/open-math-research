import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.Sum

/-! Independence after the two literal projections in CORE_FANS §3.
Both hypotheses refer to the actual projected families, not a
dimension count or genericity assumption about extra tangent rows. -/
namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators

variable {K V U W I J H : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

theorem independent_sum_of_projection195 [Fintype I] [Fintype J]
    (A : I → V) (B : J → V) (P : V →ₗ[K] U)
    (ha : LinearIndependent K (fun i => P (A i)))
    (hb : LinearIndependent K B) (hzero : ∀ j, P (B j)=0) :
    LinearIndependent K (Sum.elim A B) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hz
  rw [Fintype.sum_sum_type] at hz
  simp only [Sum.elim_inl,Sum.elim_inr] at hz
  have h1 := congrArg P hz
  simp only [map_add,map_sum,map_smul,map_zero,hzero,smul_zero,Finset.sum_const_zero,add_zero] at h1
  have hA := Fintype.linearIndependent_iff.mp ha (fun i => c (.inl i)) h1
  have h2 : ∑ j, c (.inr j) • B j = 0 := by
    simpa only [hA,zero_smul,Finset.sum_const_zero,zero_add] using hz
  have hB := Fintype.linearIndependent_iff.mp hb (fun j => c (.inr j)) h2
  rintro (i | j)
  · exact hA i
  · exact hB j

/-- First project to the scalar factor to detect all lifted scalar
products; then project to the spare rows to detect all spare products. -/
theorem coreFan_record_independent195 [Fintype I] [Fintype J] [Fintype H]
    (scalar : I → V) (spare : J → V) (core : H → V)
    (P : V →ₗ[K] U) (R : V →ₗ[K] W)
    (hs : LinearIndependent K (fun i => P (scalar i)))
    (ht : LinearIndependent K (fun j => R (spare j)))
    (hc : LinearIndependent K core)
    (hps : ∀ j, P (spare j)=0) (hpc : ∀ j, P (core j)=0)
    (hrc : ∀ j, R (core j)=0) :
    LinearIndependent K (Sum.elim scalar (Sum.elim spare core)) := by
  refine independent_sum_of_projection195 scalar _ P hs
    (independent_sum_of_projection195 spare core R ht hc hrc) ?_
  rintro (j | q)
  · exact hps j
  · exact hpc q

theorem coreFan_record_count195 {p s B k E : ℕ} (h : E≤p*B) :
    (p*B-E)+s*B+(p+s)*k=(p+s)*(B+k)-E := by
  rw [Nat.mul_add,Nat.add_mul p s B]
  omega

#print axioms coreFan_record_independent195
#print axioms coreFan_record_count195
end RectangularH3.FortyEight.SmallWide
