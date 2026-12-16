import AxisSplitCoordinates

/-! A direct diagonal obstruction for two lists of subspaces.
The right spaces need no dimension bound. -/
namespace RectangularH3.AxisGraph.Split
open Module Submodule
noncomputable section
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
variable [Module.Finite ℂ V] {s : ℕ}

omit [Module.Finite ℂ V] in
theorem project (P K : Submodule ℂ V) (h : Disjoint P K) :
    ∃ f : V →ₗ[ℂ] P, (∀ x : P, f x=x) ∧ ∀ x ∈ K, f x=0 := by
  obtain ⟨Q,hK,hQ⟩ := h.symm.exists_isCompl
  exact ⟨P.projectionOnto Q hQ.symm,projectionOnto_apply_left hQ.symm,
    fun _ hx => projectionOnto_apply_of_mem_right hQ.symm (hK hx)⟩

omit [Module.Finite ℂ V] in
theorem detects {W : Type} [AddCommGroup W] [Module ℂ W]
    (P K : Submodule ℂ V) (f : V →ₗ[ℂ] W) (h : ∀ x ∈ K, f x=0)
    (e : Basis (Fin s) ℂ W) (b : Basis (Fin s) ℂ P)
    (hd : e.det (fun i => f (b i)) ≠ 0) : Disjoint P K := by
  have hli := (e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hd)).1
  let g := f.comp P.subtype
  have he : b.constr ℂ (fun i => f (b i)) = g := by
    apply b.ext
    intro i
    exact b.constr_basis ℂ _ i
  have hi : Function.Injective g := by
    rw [← he]
    exact b.injective_constr_of_linearIndependent hli
  apply Submodule.disjoint_def.mpr
  intro x hx hk
  have hz : g (⟨x,hx⟩ : P) = g 0 := (h x hk).trans (map_zero g).symm
  exact congrArg Subtype.val (hi hz)

theorem diagonal (P K : I → Submodule ℂ V)
    (hP : ∀ i, finrank ℂ (P i)=s)
    (hD : ∀ i, Disjoint (P i) (K i))
    (hX : ∀ i j, i≠j → ¬ Disjoint (P i) (K j)) :
    Fintype.card I ≤ (finrank ℂ V).choose s := by
  choose f hf hk using fun i => project _ _ (hD i)
  let b := fun i => finBasisOfFinrankEq ℂ (P i) (hP i)
  let F : I → Alt V s := fun i => (b i).det.compLinearMap (f i)
  let E : I → Dual ℂ (Alt V s) := fun i =>
    { toFun := fun z => z (fun j => (b i j : V))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply bound_alt F
  apply LinearIndependent.of_pairwise_dual_eq_zero_one F E
  · intro i j hij
    change (b j).det (fun t => f j (b i t)) = 0
    exact Classical.byContradiction (fun h => hX i j hij (detects (P i) (K j) (f j) (hk j) (b j) (b i) h))
  · intro i
    change (b i).det (fun t => f i (b i t)) = 1
    simp only [hf]
    exact (b i).det_self

#print axioms diagonal
end
end RectangularH3.AxisGraph.Split
