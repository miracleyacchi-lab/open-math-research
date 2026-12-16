import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A single diagonal operator with distinct weights implies a genuine
column splitting. No eigenspace-position assumption is needed. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {b : ℕ}
  (S : Submodule K (Fin b → V))

def column (j : Fin b) := S.map (LinearMap.proj j)

def Split : Prop := ∀ w ∈ S, ∀ j, (Pi.single j (w j) : Fin b → V) ∈ S

def Stable (d : Fin b → K) : Prop := ∀ w ∈ S, (fun j => d j • w j) ∈ S

theorem stable_product {d : Fin b → K} (hs : Stable S d)
    (w : Fin b → V) (hw : w ∈ S) (s : Finset (Fin b)) :
    (fun j => (∏ k ∈ s, (d j - d k)) • w j) ∈ S := by
  induction s using Finset.induction_on with
  | empty => simpa using hw
  | @insert k s hk ih =>
    let v := fun j => (∏ l ∈ s, (d j - d l)) • w j
    have he : (fun j => (∏ l ∈ insert k s, (d j - d l)) • w j) =
        (fun j => d j • v j) - d k • v := by
      funext j
      rw [Finset.prod_insert hk, mul_smul, sub_smul]
      rfl
    rw [he]
    exact S.sub_mem (hs v ih) (S.smul_mem _ ih)

theorem split_of_stable {d : Fin b → K} (hd : Function.Injective d)
    (hs : Stable S d) : Split S := by
  intro w hw j
  let s := Finset.univ.erase j
  let z := ∏ k ∈ s, (d j - d k)
  have hz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk =>
    sub_ne_zero.mpr (hd.ne (Finset.ne_of_mem_erase hk).symm)
  have he : (fun i => (∏ k ∈ s, (d i - d k)) • w i) = z • (Pi.single j (w j) : Fin b → V) := by
    funext i
    by_cases h : i = j
    · subst i
      rw [Pi.smul_apply, Pi.single_eq_same]
    · have hi : i ∈ s := Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
      rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero,
        Finset.prod_eq_zero hi (sub_self _), zero_smul]
  have hm := stable_product S hs w hw s
  rw [he] at hm
  exact (S.smul_mem_iff hz).mp hm

variable [FiniteDimensional K V]

theorem split_dimension (hs : Split S) :
    ∑ j, finrank K (column S j) = finrank K S := by
  let g : (∀ j, column S j) →ₗ[K] Fin b → V :=
    LinearMap.piMap fun j => (column S j).subtype
  have hi : Function.Injective g := by
    intro u v huv
    funext j
    exact Subtype.ext (congrFun huv j)
  have he : LinearMap.range g = S := by
    apply le_antisymm
    · rintro _ ⟨u,rfl⟩
      rw [← Finset.univ_sum_single (g u)]
      apply Submodule.sum_mem
      intro j _
      obtain ⟨w,hw,hj⟩ := Submodule.mem_map.mp (u j).property
      change (Pi.single j (u j).val : Fin b → V) ∈ S
      rw [← hj]
      exact hs w hw j
    · intro w hw
      exact ⟨fun j => ⟨w j,Submodule.mem_map.mpr ⟨w,hw,rfl⟩⟩,rfl⟩
  have ht := LinearMap.finrank_range_of_inj hi
  rw [he, Module.finrank_pi_fintype] at ht
  exact ht.symm

#print axioms stable_product
#print axioms split_of_stable
#print axioms split_dimension
end
end RectangularH3.FortyEight
