import MainAssembly129
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! MF5: the actual owners are retained as named vectors in each true
column kernel basis, at its exact dimension. Nothing about the rank of
the physical arm family is assumed here. -/
namespace RectangularH3.FortyEight.Fourier.Main
open scoped BigOperators
open Module
noncomputable section

variable {I V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

structure KernelRoster (π : V →ₗ[ℂ] W) (n : ℕ) (owner : I → V) where
  basis : Basis (Fin n) ℂ (LinearMap.ker π)
  slot : I ↪ Fin n
  owner_eq : ∀ i, (basis (slot i) : V) = owner i

/-- An independent list of actual kernel vectors is a sublist of a full
basis of the same kernel, and retains an explicit owner embedding. -/
theorem kernel_roster [FiniteDimensional ℂ V] (π : V →ₗ[ℂ] W)
    (owner : I → V) (howner : LinearIndependent ℂ owner)
    (hzero : ∀ i, π (owner i) = 0) :
    Nonempty (KernelRoster π (finrank ℂ (LinearMap.ker π)) owner) := by
  classical
  let K := LinearMap.ker π
  let v (i : I) : K := ⟨owner i,LinearMap.mem_ker.mpr (hzero i)⟩
  have hv : LinearIndependent ℂ v := by
    exact LinearIndependent.of_comp K.subtype howner
  let S : Set K := Set.range v
  let hs : LinearIndepOn ℂ id S := hv.linearIndepOn_id
  let Q : Set K := hs.extend (Set.subset_univ S)
  let B : Basis Q ℂ K := Basis.extend hs
  let _ : Fintype Q := B.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ K)
  have hdim : Fintype.card Q = finrank ℂ K := (Module.finrank_eq_card_basis B).symm
  let e : Q ≃ Fin (finrank ℂ K) := (Fintype.equivFin Q).trans (finCongr hdim)
  let f : I ↪ Q :=
    ⟨fun i => ⟨v i, Basis.subset_extend hs (Set.mem_range_self i)⟩,
      fun _ _ he => hv.injective (congrArg Subtype.val he)⟩
  refine ⟨⟨B.reindex e,f.trans e.toEmbedding,?_⟩⟩
  intro i
  rw [Basis.reindex_apply]
  change ((B (e.symm (e (f i)))) : V) = owner i
  rw [Equiv.symm_apply_apply]
  exact congrArg Subtype.val (Basis.extend_apply_self hs (f i))

variable {O Tail : Type*} [Fintype O] [AddCommGroup Tail] [Module ℂ Tail]
  [FiniteDimensional ℂ Tail]

theorem mainSpace_dim :
    finrank ℂ (MainSpace O Tail) = 5+2*Fintype.card O+finrank ℂ Tail := by
  unfold MainSpace
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_fin_fun,
    Module.finrank_pi_fintype]
  simp [mul_comm,add_assoc]

theorem mainTarget_dim :
    finrank ℂ (Target O) = 2+Fintype.card O := by
  simp [Target,Module.finrank_prod]

theorem assembled_kernel_dim (lam η u : ℂ) (μ : O → ℂ) (hlam : lam ≠ 0) (hu : u ≠ 0) :
    finrank ℂ (LinearMap.ker (assembledColumn (Tail := Tail) lam η u μ)) =
      3+Fintype.card O+finrank ℂ Tail := by
  let π := assembledColumn (Tail := Tail) lam η u μ
  have h := LinearMap.finrank_range_add_finrank_ker π
  have hr : LinearMap.range π = ⊤ :=
    LinearMap.range_eq_top.mpr (assembledColumn_surjective lam η u μ hlam hu)
  rw [hr,finrank_top,mainSpace_dim,mainTarget_dim] at h
  change finrank ℂ (LinearMap.ker π) = _
  omega

/-- The index is exactly a-q-1 after choosing the honest first space
of dimension a, with q-1 ordinary two-spaces. -/
theorem assembled_kernel_roster (lam η u : ℂ) (μ : O → ℂ) (hlam : lam ≠ 0) (hu : u ≠ 0)
    {a q : ℕ} (ha : 5+2*Fintype.card O+finrank ℂ Tail = a)
    (hq : Fintype.card O+1 = q) (owner : I → MainSpace O Tail)
    (howner : LinearIndependent ℂ owner)
    (hzero : ∀ i, assembledColumn lam η u μ (owner i) = 0) :
    Nonempty (KernelRoster (assembledColumn lam η u μ) (a-q-1) owner) := by
  have he := assembled_kernel_dim (Tail := Tail) lam η u μ hlam hu
  have hdim : finrank ℂ (LinearMap.ker (assembledColumn (Tail := Tail) lam η u μ)) = a-q-1 := by
    omega
  simpa only [hdim] using kernel_roster (assembledColumn lam η u μ) owner howner hzero

#print axioms kernel_roster
#print axioms assembled_kernel_dim
#print axioms assembled_kernel_roster
end
end RectangularH3.FortyEight.Fourier.Main
