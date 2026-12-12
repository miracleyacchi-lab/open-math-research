import ResearchVerification.Friedland.RectH2.SupportDimension

/-! RECT-H2 original proof, 206ad431 §3.2 and canonical paper §5:
the actual scalar tests on residual columns. Duality turns the support
dimension bound into the Hall inequalities. One common dummy space
is adjoined exactly as in the original proof. -/
namespace ResearchVerification.Friedland.RectH2.DiagonalCompletion

open Module
open LinearRado SupportDimension
variable {I E W D F : Type}
variable [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]

/-- The available scalar tests are precisely pullbacks of linear
functionals on the actual column, not arbitrary rows on the kernel. -/
def tests (C : I → E →ₗ[ℂ] W) (i : I) : Submodule ℂ (Module.Dual ℂ E) :=
  LinearMap.range (C i).dualMap

theorem coannihilator_join [Fintype I] [DecidableEq I]
    (C : I → E →ₗ[ℂ] W) (s : Finset I) :
    (join (tests C) s).dualCoannihilator = supported C (Finset.univ \ s) := by
  classical
  ext v
  rw [Submodule.mem_dualCoannihilator]
  change (∀ φ ∈ join (tests C) s, φ v=0) ↔
    (∀ i, i ∉ Finset.univ \ s → C i v=0)
  constructor
  · intro h i hi
    have his : i ∈ s := by
      by_contra hn
      exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hn⟩)
    apply (Module.forall_dual_apply_eq_zero_iff ℂ (C i v)).mp
    intro ell
    have hm : (C i).dualMap ell ∈ tests C i := ⟨ell,rfl⟩
    exact h _ (le_join (tests C) his hm)
  · intro h
    let P := LinearMap.ker (Module.Dual.eval ℂ E v)
    have hle : join (tests C) s ≤ P := by
      apply join_le
      intro i hi φ hφ
      obtain ⟨ell,rfl⟩ := hφ
      apply LinearMap.mem_ker.mpr
      change ell (C i v)=0
      rw [h i (by simp [hi]),map_zero]
    intro φ hφ
    exact LinearMap.mem_ker.mp (hle hφ)

/-- The exact rank identity used in the paper, with the complement
of the available columns as the common annihilator. -/
theorem test_rank_identity [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E]
    (C : I → E →ₗ[ℂ] W) (s : Finset I) :
    finrank ℂ (join (tests C) s) +
      finrank ℂ (supported C (Finset.univ \ s)) = finrank ℂ E := by
  rw [← coannihilator_join]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq _

section Dummy
variable [AddCommGroup F] [Module ℂ F] [AddCommGroup D] [Module ℂ D]

/-- Adjoin the SAME unconstrained dummy space to each available space. -/
def augment (L : Submodule ℂ F) : Submodule ℂ (F × D) where
  carrier := {x | x.1 ∈ L}
  zero_mem' := L.zero_mem
  add_mem' := fun hx hy => L.add_mem hx hy
  smul_mem' := fun a _ hx => L.smul_mem a hx

theorem augment_join (L : I → Submodule ℂ F) (s : Finset I)
    (hs : s.Nonempty) :
    join (fun i => augment (D:=D) (L i)) s = augment (D:=D) (join L s) := by
  let P := join (fun i => augment (D:=D) (L i)) s
  apply le_antisymm
  · apply join_le
    intro i hi v hv
    exact le_join L hi hv
  · intro v hv
    let inl : F →ₗ[ℂ] (F × D) := {
      toFun := fun x => (x,0)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
    have hle : join L s ≤ P.comap inl := by
      apply join_le
      intro i hi x hx
      change (x,0) ∈ P
      exact le_join (fun i => augment (D:=D) (L i)) hi hx
    have h1 : (v.1,0) ∈ P := hle hv
    obtain ⟨i,hi⟩ := hs
    have h2 : (0,v.2) ∈ P :=
      le_join (fun i => augment (D:=D) (L i)) hi (L i).zero_mem
    have h := P.add_mem h1 h2
    simpa using h

noncomputable def augmentEquiv (L : Submodule ℂ F) :
    (L × D) ≃ₗ[ℂ] augment (D:=D) L where
  toFun x := ⟨(x.1.val,x.2),x.1.property⟩
  invFun x := (⟨x.val.1,x.property⟩,x.val.2)
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_add' x y := by apply Subtype.ext; rfl
  map_smul' a x := by apply Subtype.ext; rfl

theorem augment_finrank [FiniteDimensional ℂ F] [FiniteDimensional ℂ D]
    (L : Submodule ℂ F) :
    finrank ℂ (augment (D:=D) L)=finrank ℂ L+finrank ℂ D := by
  rw [← (augmentEquiv (D:=D) L).finrank_eq,Module.finrank_prod]

end Dummy

/-- One actual scalar test per column suffices whenever the original
support dimension bound is available. The dummy coordinates are
discarded only after selecting a full basis in the enlarged dual. -/
theorem separate_of_support_bound [Fintype I] [DecidableEq I]
    [FiniteDimensional ℂ E]
    (C : I → E →ₗ[ℂ] W)
    (hdim : finrank ℂ E≤Fintype.card I)
    (hcap : ∀ s : Finset I, finrank ℂ (supported C s) ≤ s.card) :
    ∃ ell : I → Module.Dual ℂ W,
      ∀ v : E, (∀ i, ell i (C i v)=0) → v=0 := by
  classical
  let d := Fintype.card I-finrank ℂ E
  let D₀ := Fin d → ℂ
  let L := tests C
  have hd : finrank ℂ D₀=d := by simp [D₀,Module.finrank_fintype_fun_eq_card]
  have hHall : ∀ s : Finset I, s.card ≤ finrank ℂ
      (join (fun i => augment (D:=D₀) (L i)) s) := by
    intro s
    by_cases hs : s=∅
    · subst s
      simp
    rw [augment_join L s (Finset.nonempty_iff_ne_empty.mpr hs),augment_finrank,hd]
    have hR := test_rank_identity C s
    have hS := hcap (Finset.univ \ s)
    have hc : (Finset.univ \ s).card+s.card=Fintype.card I := by
      simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
    change finrank ℂ (join L s)+finrank ℂ (supported C (Finset.univ \ s))=finrank ℂ E at hR
    dsimp [d]
    omega
  obtain ⟨g,hg,hgi⟩ := independent_representatives
    (fun i => augment (D:=D₀) (L i)) hHall
  have hfull : Fintype.card I=finrank ℂ (Module.Dual ℂ E × D₀) := by
    rw [Module.finrank_prod,Subspace.dual_finrank_eq,hd]
    dsimp [d]
    omega
  have hb := hgi.span_eq_top_of_card_eq_finrank' hfull
  have hrow (i : I) : ∃ ell : Module.Dual ℂ W, (C i).dualMap ell=(g i).1 := by
    have H := hg i
    change (g i).1 ∈ LinearMap.range (C i).dualMap at H
    exact H
  choose ell hell using hrow
  refine ⟨ell,?_⟩
  intro v hv
  let ev : (Module.Dual ℂ E × D₀) →ₗ[ℂ] ℂ := {
    toFun := fun a => a.1 v
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hz : Submodule.span ℂ (Set.range g) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (g i).1 v=0
    rw [← hell i]
    exact hv i
  rw [hb] at hz
  apply (Module.forall_dual_apply_eq_zero_iff ℂ v).mp
  intro φ
  have h : (φ, (0:D₀)) ∈ LinearMap.ker ev := hz (Submodule.mem_top)
  exact LinearMap.mem_ker.mp h

/-- Combine the original symmetry argument with the full dummy-space
linear Hall–Rado conclusion, retaining actual column pullbacks. -/
theorem symmetric_diagonal_completion [Fintype I] [DecidableEq I]
    [FiniteDimensional ℂ E]
    (C : I → E →ₗ[ℂ] W) (f : ℕ → ℕ)
    (hinj : ∀ v : E, (∀ i, C i v=0) → v=0)
    (hdim : finrank ℂ E≤Fintype.card I)
    (hsym : ∀ s : Finset I, finrank ℂ (supported C s)=f s.card) :
    ∃ ell : I → Module.Dual ℂ W,
      ∀ v : E, (∀ i, ell i (C i v)=0) → v=0 :=
  separate_of_support_bound C hdim (support_card_bound C f hinj hdim hsym)

#print axioms coannihilator_join
#print axioms test_rank_identity
#print axioms augment_join
#print axioms augment_finrank
#print axioms separate_of_support_bound
#print axioms symmetric_diagonal_completion
end ResearchVerification.Friedland.RectH2.DiagonalCompletion
