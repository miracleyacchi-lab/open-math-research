import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import SharedSpineFullMultibatchPencil
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
namespace RectangularH3.SharedSpine
open Module LinearMap

/-- The original fixed-P equations give the ENTIRE actual dual pencil,
not just an included list of normal covectors. -/
theorem fixedP_prescribed_entire_pencil
    {K V D I : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D] [Fintype I]
    (A : V →ₗ[K] V) (P : V →ₗ[K] D) (lam : K)
    (r : I → Dual K V) (theta : I → Dual K D)
    (hd : Fintype.card I = finrank K D) (hr : LinearIndependent K r)
    (hEq : ∀ i v, r i (A v) + theta i (P v) = lam * r i v)
    (hRank : Function.Injective (((A - lam • LinearMap.id).prod P) : V →ₗ[K] V × D)) :
    Submodule.span K (Set.range (fun i => (r i).coprod (theta i))) =
      (LinearMap.range ((A - lam • LinearMap.id).prod P)).dualAnnihilator := by
  let f := fun i => (r i).coprod (theta i)
  let L := (A - lam • LinearMap.id).prod P
  have hli : LinearIndependent K f := by
    apply LinearIndependent.of_comp (inl K V D).dualMap
    have h₀ : (inl K V D).dualMap ∘ f = r := by
      funext i
      apply LinearMap.ext
      intro v
      simp [f]
    rwa [h₀]
  apply Submodule.eq_of_le_of_finrank_le
  · refine Submodule.span_le.mpr ?_
    rintro - ⟨i,rfl⟩
    refine (Submodule.mem_dualAnnihilator _).mpr ?_
    rintro _ ⟨v,rfl⟩
    change ((r i).coprod (theta i)) (L v) = 0
    simp only [L, LinearMap.prod_apply, coprod_apply, Function.prod_apply, LinearMap.sub_apply, LinearMap.smul_apply, id_apply,map_sub,map_smul,smul_eq_mul]
    have h := hEq i v
    rw [sub_add_eq_add_sub,h,sub_self]
  · have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range L)
    rw [LinearMap.finrank_range_of_inj hRank,Module.finrank_prod] at hdim
    change finrank K (LinearMap.range L).dualAnnihilator ≤ finrank K (Submodule.span K (Set.range f))
    rw [finrank_span_eq_card hli,hd]
    omega
#print axioms fixedP_prescribed_entire_pencil
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Module Matrix LinearMap
/-- Every original rectangular shift pencil has full domain rank, including
λ=0. The proved exact one-dimensional annihilator supplies the rank. -/
theorem shiftBlock_full_domain_rank {K : Type} [Field K] {n : ℕ} (lam : K) :
    Function.Injective ((blockFp n - lam • blockF0 n) : (Fin (n+1) → K) →ₗ[K] (Fin (n+2) → K)) := by
  classical
  let L : (Fin (n+1) → K) →ₗ[K] (Fin (n+2) → K) := blockFp n - lam • blockF0 n
  let phi : Dual K (Fin (n+2) → K) :=
    Fintype.linearCombination K (fun j : Fin (n+2) => lam ^ j.val)
  have hg (j : Fin (n+2)) (c : K) : phi (Pi.single j c) = c * lam ^ j.val := by
    simp [phi,Fintype.linearCombination_apply_single,smul_eq_mul]
  have hp : phi ≠ 0 := by
    intro he
    have h := hg 0 1
    rw [he,LinearMap.zero_apply] at h
    simp at h
  have hs : (LinearMap.range L).dualAnnihilator = Submodule.span K {phi} := by
    ext ψ
    have ht : ψ ∈ (LinearMap.range L).dualAnnihilator ↔
        ∀ y, ψ ((blockFp n) y - lam • (blockF0 n) y) = 0 := by
      rw [Submodule.mem_dualAnnihilator]
      constructor
      · intro h y
        exact h _ ⟨y,rfl⟩
      · intro h w hw
        obtain ⟨y,rfl⟩ := hw
        exact h y
    rw [ht,shiftBlock_pencil_annihilator,Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c,hc⟩
      refine ⟨c,?_⟩
      apply LinearMap.pi_ext
      intro j r
      have hh : (Pi.single j r : Fin (n+2) → K) = r • Pi.single j 1 := by
        funext i
        rcases eq_or_ne i j with rfl | hi
        · simp
        · simp [Pi.single_eq_of_ne hi]
      rw [LinearMap.smul_apply,hg,hh,map_smul,hc,smul_eq_mul,smul_eq_mul,mul_left_comm]
    · rintro ⟨c,rfl⟩
      exact ⟨c,fun j => by simp [hg,LinearMap.smul_apply,smul_eq_mul]⟩
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range L)
  rw [hs,finrank_span_singleton hp,Module.finrank_pi,Fintype.card_fin] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_pi,Fintype.card_fin] at h2
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  change finrank K (LinearMap.ker L) = 0
  omega
#print axioms shiftBlock_full_domain_rank
end RectangularH3.SharedSpine
