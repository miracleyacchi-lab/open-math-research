import PaperContactUpper331405
import SharedSpineArbitraryRankPencil
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace RectangularH3.PaperPencil
open Module LinearMap Matrix
noncomputable section
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable {I O : Type*} [Fintype I] [Fintype O]

/-- The actual paper A_Γ on the direct sum of fixed K_i. -/
def paperGammaMap1405 (K : I → Submodule ℂ W) (Γ : Matrix O I ℂ) :
    (∀ i, K i) →ₗ[ℂ] (O → W) where
  toFun F j := ∑ i, Γ j i • (F i).val
  map_add' := by
    intro x y
    funext j
    simp [smul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext j
    simp only [RingHom.id_apply,Pi.smul_apply,SetLike.val_smul,smul_smul,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

omit [FiniteDimensional ℂ W] [Fintype O] in
theorem paperGammaMap_pencil1405
    (K : I → Submodule ℂ W) (Γ Δ : Matrix O I ℂ) (t : ℂ) :
    paperGammaMap1405 K (Γ+t • Δ) =
      paperGammaMap1405 K Γ+t • paperGammaMap1405 K Δ := by
  apply LinearMap.ext
  intro x
  funext j
  change (∑ i, (Γ j i+t*Δ j i) • (x i).val) =
    (∑ i, Γ j i • (x i).val) + t • (∑ i, Δ j i • (x i).val)
  simp only [add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]

/-- V24 7.1: the literal variations Δ of the coefficient matrix fill P^h
on the same F. Maximal rank of A_Γ then places all those values in
the actual range A_Γ via the accepted arbitrary-pencil lemma.
This is the surjectivity of X→P^h, not a presumed generic dimension. -/
theorem paper_gamma_range_contains_P_rows1405
    (K : I → Submodule ℂ W) (Γ : Matrix O I ℂ) (F : ∀ i, K i)
    (P : Submodule ℂ W)
    (hspan : Submodule.span ℂ (Set.range (fun i => (F i).val))=P)
    (hF : paperGammaMap1405 K Γ F=0)
    (hMax : ∀ Γ' : Matrix O I ℂ,
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ'))≤
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ))) :
    ∀ y : O → P, ∃ x : ∀ i, K i, ∀ j, paperGammaMap1405 K Γ x j=(y j).val := by
  classical
  intro y
  let S := Fintype.linearCombination ℂ (fun i => (F i).val)
  have hr : LinearMap.range S=P := (Fintype.range_linearCombination _ _).trans hspan
  have hY (j : O) : ∃ v : I→ℂ, S v=(y j).val := by
    have h : (y j).val ∈ S.range := by simpa only [hr] using (y j).property
    exact h
  choose V hV using hY
  let Δ : Matrix O I ℂ := fun j i => V j i
  have hΔ : paperGammaMap1405 K Δ F=(fun j => (y j).val) := by
    funext j
    exact hV j
  have hRank (t : ℂ) :
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ+t • paperGammaMap1405 K Δ))≤
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) := by
    rw [←paperGammaMap_pencil1405]
    exact hMax _
  have h := RectangularH3.SharedSpine.linear_rank_pencil_maps_ker
    (paperGammaMap1405 K Γ) (paperGammaMap1405 K Δ) hRank (LinearMap.mem_ker.mpr hF)
  obtain ⟨x,hx⟩ := h
  rw [hΔ] at hx
  exact ⟨x,congrFun hx⟩

/-- The paper space X={X∈⊕K_i : Γ X∈P^h}. -/
def paperGammaX1405 (K : I → Submodule ℂ W) (Γ : Matrix O I ℂ)
    (P : Submodule ℂ W) : Submodule ℂ (∀ i, K i) :=
  ⨅ j, P.comap ((LinearMap.proj j).comp (paperGammaMap1405 K Γ))

omit [FiniteDimensional ℂ W] [Fintype O] in
theorem paperGammaX_mem1405 (K : I → Submodule ℂ W) (Γ : Matrix O I ℂ)
    (P : Submodule ℂ W) (x : ∀ i, K i) :
    x∈paperGammaX1405 K Γ P ↔ ∀ j, paperGammaMap1405 K Γ x j∈P := by
  simp [paperGammaX1405]

/-- Exact dim X=ν+h p on the fixed same Γ,F, with ν the true
kernel dimension. Rank maximality is consumed from the original family. -/
theorem paper_gamma_X_dimension1405
    (K : I → Submodule ℂ W) (Γ : Matrix O I ℂ) (F : ∀ i, K i)
    (P : Submodule ℂ W)
    (hspan : Submodule.span ℂ (Set.range (fun i => (F i).val))=P)
    (hF : paperGammaMap1405 K Γ F=0)
    (hMax : ∀ Γ' : Matrix O I ℂ,
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ'))≤
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ))) :
    finrank ℂ (paperGammaX1405 K Γ P)=
      finrank ℂ (LinearMap.ker (paperGammaMap1405 K Γ))+
        Fintype.card O*finrank ℂ P := by
  classical
  let A := paperGammaMap1405 K Γ
  let X := paperGammaX1405 K Γ P
  let read : X →ₗ[ℂ] (O→P) :=
    LinearMap.pi fun j =>
      (((LinearMap.proj j).comp A).comp X.subtype).codRestrict P
      (fun x => (paperGammaX_mem1405 K Γ P x.val).mp x.property j)
  have hs : Function.Surjective read := by
    intro y
    obtain ⟨x,hx⟩ := paper_gamma_range_contains_P_rows1405 K Γ F P hspan hF hMax y
    have hmem : x∈X := (paperGammaX_mem1405 K Γ P x).mpr
      (fun j => hx j ▸ (y j).property)
    refine ⟨⟨x,hmem⟩,?_⟩
    funext j
    apply Subtype.ext
    exact hx j
  have hle : LinearMap.ker A≤X := by
    intro x hx
    apply (paperGammaX_mem1405 K Γ P x).mpr
    intro j
    have he := LinearMap.mem_ker.mp hx
    change A x j∈P
    rw [he]
    exact P.zero_mem
  have hk : LinearMap.ker read=(LinearMap.ker A).comap X.subtype := by
    ext x
    simp only [LinearMap.mem_ker,Submodule.mem_comap]
    constructor
    · intro hx
      funext j
      exact congrArg Subtype.val (congrFun hx j)
    · intro hx
      funext j
      apply Subtype.ext
      exact congrFun hx j
  have he := congrArg (fun S : Submodule ℂ X => finrank ℂ S) hk
  have he' := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hd := read.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_pi_fintype] at hd
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hd
  change finrank ℂ X=finrank ℂ (LinearMap.ker A)+Fintype.card O*finrank ℂ P
  rw [he,he'] at hd
  exact hd.symm.trans (Nat.add_comm _ _)

#print axioms paper_gamma_range_contains_P_rows1405
#print axioms paper_gamma_X_dimension1405
end
end RectangularH3.PaperPencil
