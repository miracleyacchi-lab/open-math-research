import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Exact rank and combination facts used by the finite linear Rado
induction in the final step of BOUNDARY. -/
namespace RectangularH3.OddBoundary139

open Module Submodule

/-- Finite sum of the subspaces, with empty sum bottom. -/
def joint {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    (U : I → Submodule K V) (S : Finset I) := S.sup U

theorem joint_map {K V W I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (U : I → Submodule K V) (S : Finset I) (f : V →ₗ[K] W) :
    joint (fun i => (U i).map f) S = (joint U S).map f := by
  classical
  unfold joint
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [ih,Submodule.map_sup]

/-- Quotient dimension inside the *actual* sum of the old kill space and
the new subspace. This is the dimension identity used in both Rado cases. -/
theorem quotient_joint_dim {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (H P : Submodule K V) :
    finrank K (P.map H.mkQ) + finrank K H = finrank K ↥(H ⊔ P) := by
  let f := H.mkQ.domRestrict (H ⊔ P)
  have hr : LinearMap.range f = P.map H.mkQ := by
    unfold f
    rw [LinearMap.range_domRestrict,Submodule.map_sup,Submodule.mkQ_map_self,bot_sup_eq]
  have hk : LinearMap.ker f = H.comap (H ⊔ P).subtype := by
    simp [f,LinearMap.ker_domRestrict]
  have hd : finrank K (LinearMap.ker f) = finrank K H := by
    rw [hk]
    exact (Submodule.comapSubtypeEquivOfLe le_sup_left).finrank_eq
  rw [← hr,← hd]
  exact f.finrank_range_add_finrank_ker

/-- Glue a selection in `H` to actual lifts of an independent quotient
selection. No assumption on the numeric size of either set is needed. -/
theorem merge_across_quotient {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    {T Q : Set I} {H : Submodule K V} {v : I→V}
    (hv : LinearIndepOn K v T) (hH : ∀ i∈T, v i∈H)
    (hq : LinearIndepOn K (fun i => H.mkQ (v i)) Q) :
    LinearIndepOn K v (T ∪ Q) := by
  have hp : LinearIndependent K (H.mkQ ∘ fun i : Q => v i) := hq
  have hd : Disjoint (span K (v '' Q)) H := by
    have h := Submodule.range_ker_disjoint hp
    simpa only [Set.image_eq_range,Submodule.ker_mkQ] using h
  have hsub : span K (v '' T) ≤ H := Submodule.span_le.mpr (by
    rintro x ⟨i,hi,rfl⟩
    exact hH i hi)
  have hi : LinearIndepOn K v Q := LinearIndependent.of_comp H.mkQ hp
  exact hv.union hi (hd.symm.mono_left hsub)

#print axioms joint_map
#print axioms quotient_joint_dim
#print axioms merge_across_quotient
end RectangularH3.OddBoundary139
