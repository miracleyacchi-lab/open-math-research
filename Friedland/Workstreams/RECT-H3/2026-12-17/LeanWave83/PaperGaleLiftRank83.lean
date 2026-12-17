import PaperFixedSupport83
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Exact rank of the projection of the supported lift space. The only
nonlinear input is supplied separately: that supported right-hand sides
belong to the range of this actual Gale map. -/
namespace RectangularH3.Paper
open Matrix Module
open scoped BigOperators
variable {K V I H : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype I] [Fintype H]

def galeLabels83 (G : Matrix H I K) (Klabel : I → Submodule K V) :
    (∀ i, Klabel i) →ₗ[K] (H → V) where
  toFun x h := ∑ i, G h i • (x i : V)
  map_add' x y := by
    funext h
    change (∑ i, G h i • ((x i : V)+(y i : V))) = _
    simp only [smul_add,Finset.sum_add_distrib]
    rfl
  map_smul' a x := by
    funext h
    change (∑ i, G h i • (a • (x i : V))) = a • ∑ i, G h i • (x i : V)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _

def galeSupported83 (G : Matrix H I K) (P : Submodule K V)
    (Klabel : I → Submodule K V) :=
  (Submodule.pi Set.univ (fun _ : H => P)).comap (galeLabels83 G Klabel)

omit [FiniteDimensional K V] [Fintype H] in
theorem fixed_labels_supported83 (G : Matrix H I K) (P : Submodule K V)
    (Klabel : I → Submodule K V) :
    LinearMap.ker (quotientLabels83 P Klabel) ≤ galeSupported83 G P Klabel := by
  intro x hx
  have hh (i : I) : (x i : V) ∈ P := by
    apply (Submodule.Quotient.mk_eq_zero P).mp
    exact congrFun (LinearMap.mem_ker.mp hx) i
  change galeLabels83 G Klabel x ∈ Submodule.pi Set.univ (fun _ : H => P)
  rw [Submodule.mem_pi]
  intro h _
  exact P.sum_mem fun i _ => P.smul_mem _ (hh i)

theorem gale_lift_projection_rank83 (G : Matrix H I K) (P : Submodule K V)
    (Klabel : I → Submodule K V)
    (hP : Submodule.pi Set.univ (fun _ : H => P) ≤ LinearMap.range (galeLabels83 G Klabel)) :
    finrank K (LinearMap.range ((quotientLabels83 P Klabel).domRestrict
      (galeSupported83 G P Klabel))) + (∑ i, finrank K (Klabel i ⊓ P : Submodule K V)) =
      finrank K (LinearMap.ker (galeLabels83 G Klabel)) + Fintype.card H * finrank K P := by
  let S := galeSupported83 G P Klabel
  let D := (quotientLabels83 P Klabel).domRestrict S
  have ht := D.finrank_range_add_finrank_ker
  have hs := lift_preimage_finrank78 (galeLabels83 G Klabel)
    (Submodule.pi Set.univ (fun _ : H => P)) hP
  have hk : finrank K (LinearMap.ker D) = finrank K (LinearMap.ker (quotientLabels83 P Klabel)) := by
    rw [LinearMap.ker_domRestrict, ← S.finrank_map_subtype_eq, Submodule.map_comap_subtype,
      inf_eq_right.mpr (fixed_labels_supported83 G P Klabel)]
  have hdim : finrank K (Submodule.pi Set.univ (fun _ : H => P)) = Fintype.card H * finrank K P := by
    let e : (H → P) ≃ₗ[K] Submodule.pi Set.univ (fun _ : H => P) :=
      { toFun := fun x => ⟨fun i => x i, fun i _ => (x i).property⟩
        invFun := fun x i => ⟨x.val i, x.property i (Set.mem_univ i)⟩
        left_inv := fun x => funext fun i => Subtype.ext rfl
        right_inv := fun x => Subtype.ext rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [← e.finrank_eq, Module.finrank_pi_fintype]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
  rw [hk,fixedSupport_rank83] at ht
  rw [hdim] at hs
  exact ht.trans hs

#print axioms gale_lift_projection_rank83
end RectangularH3.Paper
