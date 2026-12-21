import X2ExceptionalTensor0134

/-! The exceptional X.2 source consists of all free third directions
at the original selected basic labels, not of one stored z per label. -/
namespace RectangularH3.X2

open TensorProduct
variable {k V Z L : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup Z] [Module k Z]

def basicTensorColumn0203 (y : V) : Z →ₗ[k] V ⊗[k] Z :=
  TensorProduct.mk k V Z y

theorem actual_basic_tensor_range_0203 (y : L → V) (s : Finset L) :
    let B := Submodule.span k (Set.range (fun l : s => y l))
    s.sup (fun l => (basicTensorColumn0203 (k:=k) (Z:=Z) (y l)).range) =
      (TensorProduct.map B.subtype (LinearMap.id : Z →ₗ[k] Z)).range := by
  classical
  let B := Submodule.span k (Set.range (fun l : s => y l))
  let W := s.sup (fun l => (basicTensorColumn0203 (k:=k) (Z:=Z) (y l)).range)
  change W = (TensorProduct.map B.subtype (LinearMap.id : Z →ₗ[k] Z)).range
  rw [TensorProduct.range_map_eq_span_tmul]
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro l hl t ht
    obtain ⟨z,rfl⟩ := ht
    apply Submodule.subset_span
    exact ⟨⟨y l,Submodule.subset_span ⟨⟨l,hl⟩,rfl⟩⟩,z,rfl⟩
  · apply Submodule.span_le.mpr
    rintro t ⟨v,z,rfl⟩
    change ((v : V) ⊗ₜ[k] z) ∈ W
    refine Submodule.span_induction (p := fun x _ => (x ⊗ₜ[k] z) ∈ W) ?_ ?_ ?_ ?_ v.2
    · rintro x ⟨l,rfl⟩
      exact Finset.le_sup (f := fun l => (basicTensorColumn0203 (k:=k) (Z:=Z) (y l)).range)
        l.2 (LinearMap.mem_range_self _ z)
    · simp
    · intro u v _ _ hu hv
      rw [TensorProduct.add_tmul]
      exact W.add_mem hu hv
    · intro c v _ hv
      rw [← TensorProduct.smul_tmul']
      exact W.smul_mem c hv

theorem actual_exceptional_free_budget_0203
    [FiniteDimensional k V] [FiniteDimensional k Z]
    (y : L → V) (s : Finset L) (H₀ : Submodule k (V ⊗[k] Z))
    (K ell Bj δ p : ℕ)
    (hZ : Module.finrank k Z = ell)
    (hB : Module.finrank k (Submodule.span k (Set.range (fun l : s => y l))) + Bj = K)
    (hH : Module.finrank k H₀ + δ = K * ell)
    (hcap : p + Bj * ell ≤ δ) :
    p ≤ Module.finrank k ↑((s.sup
        (fun l => (basicTensorColumn0203 (k:=k) (Z:=Z) (y l)).range)).map H₀.mkQ) := by
  rw [actual_basic_tensor_range_0203, ← LinearMap.range_comp]
  exact exceptional_tensor_rank_0134 _ H₀ K ell Bj δ p hZ hB hH hcap

#print axioms actual_basic_tensor_range_0203
#print axioms actual_exceptional_free_budget_0203

end RectangularH3.X2
