import AxisPivotFan

/-! Greedy disjointization of separating rows on a common kernel.
If every sufficiently large residual label pool separates all vectors
in K, each chosen row can lower the current kernel dimension by one.
The argument uses no generic independence between receiver groups. -/
namespace RectangularH3.AxisGraph.Pivot
noncomputable section

variable {V R S : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [Fintype S] [DecidableEq R]

theorem descend (W : (S ↪ R) → Submodule ℂ V) (reserve n : ℕ)
    (K : Submodule ℂ V) (pool : Finset R)
    (hsize : n*Fintype.card S + reserve ≤ pool.card)
    (hdim : Module.finrank ℂ K ≤ n)
    (hsep : ∀ U : Finset R, U ⊆ pool → Fintype.card S + reserve ≤ U.card →
      ∀ v ∈ K, (∀ e : S ↪ R, (∀ t, e t ∈ U) → v ∈ W e) → v=0) :
    ∃ s : Fin n → S ↪ R, (∀ i t, s i t ∈ pool) ∧
      (∀ i j t u, s i t = s j u → i=j) ∧
      ∀ v ∈ K, (∀ i, v ∈ W (s i)) → v=0 := by
  induction n generalizing K pool with
  | zero =>
    refine ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    intro v hv _
    rw [Submodule.finrank_eq_zero.mp (by omega : Module.finrank ℂ K = 0)] at hv
    exact hv
  | succ n ih =>
    rw [Nat.succ_mul] at hsize
    have hex : ∃ e : S ↪ R, (∀ t, e t ∈ pool) ∧ Module.finrank ℂ (K ⊓ W e : Submodule ℂ V) ≤ n := by
      by_cases hz : K = ⊥
      · obtain ⟨e⟩ : Nonempty (S ↪ ↥pool) := Function.Embedding.nonempty_of_card_le
          (by rw [Fintype.card_coe]; omega)
        exact ⟨e.trans (Function.Embedding.subtype _),fun t => (e t).property, by
          rw [hz,bot_inf_eq]
          exact le_trans (Submodule.finrank_eq_zero.mpr rfl).le (Nat.zero_le _)⟩
      obtain ⟨v,hv,hv0⟩ := (Submodule.ne_bot_iff K).mp hz
      have he : ∃ e : S ↪ R, (∀ t, e t ∈ pool) ∧ v ∉ W e := by
        by_contra! h
        exact hv0 (hsep pool (by exact fun _ h => h) (by omega) v hv h)
      obtain ⟨e,he,hne⟩ := he
      have hlt : K ⊓ W e < K :=
        lt_of_le_not_ge inf_le_left (fun h => hne ((show v ∈ K ⊓ W e from h hv).2))
      have hf := Submodule.finrank_lt_finrank_of_lt hlt
      exact ⟨e,he,by omega⟩
    obtain ⟨e,he,hed⟩ := hex
    let used := Finset.univ.map e
    have hsub : used ⊆ pool := by
      intro r hr
      obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hr
      exact he t
    let rest := pool \ used
    have hs : n*Fintype.card S + reserve ≤ rest.card := by
      dsimp only [rest]
      rw [Finset.card_sdiff_of_subset hsub]
      have hu : used.card = Fintype.card S := by unfold used;rw [Finset.card_map,Finset.card_univ]
      omega
    obtain ⟨s,hmem,hdis,hzero⟩ := ih (K ⊓ W e) rest hs hed
      (fun U hU hc v hv => hsep U (hU.trans Finset.sdiff_subset) hc v hv.1)
    have hne (i : Fin n) (t u : S) : e t ≠ s i u := by
      intro h
      exact (Finset.mem_sdiff.mp (hmem i u)).2
        (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,h⟩)
    let f : Fin (n+1) → S ↪ R := Fin.cons e s
    have f0 : f 0 = e := Fin.cons_zero _ _
    have fs (i : Fin n) : f i.succ = s i := Fin.cons_succ _ _ _
    refine ⟨f,?_,?_,?_⟩
    · intro i t
      cases i using Fin.cases with
      | zero => rw [f0]; exact he t
      | succ i => rw [fs];exact (Finset.mem_sdiff.mp (hmem i t)).1
    · intro i j t u h
      cases i using Fin.cases with
      | zero =>
        rw [f0] at h
        cases j using Fin.cases with
        | zero => rfl
        | succ j => rw [fs] at h;exact False.elim (hne j t u h)
      | succ i =>
        rw [fs] at h
        cases j using Fin.cases with
        | zero => rw [f0] at h;exact False.elim (hne i u t h.symm)
        | succ j => rw [fs] at h; exact congrArg Fin.succ (hdis i j t u h)
    · intro v hv hall
      apply hzero v ⟨hv,by rw [← f0];exact hall 0⟩
      intro i
      rw [← fs]
      exact hall _

#print axioms descend
end
end RectangularH3.AxisGraph.Pivot
