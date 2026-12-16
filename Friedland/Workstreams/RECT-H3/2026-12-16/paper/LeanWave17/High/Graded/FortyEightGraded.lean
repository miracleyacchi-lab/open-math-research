import FortyEightSplit

/-! Column-order initial space instead of a Grassmannian torus limit.
All arguments work over any field with finite-dimensional columns. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {b : ℕ}
  (S : Submodule K (Fin b → V))

def fil (n : ℕ) : Submodule K (Fin b → V) where
  carrier := {v | v ∈ S ∧ ∀ i : Fin b, i.val < n → v i = 0}
  zero_mem' := ⟨S.zero_mem,fun _ _ => rfl⟩
  add_mem' := fun hx hy => ⟨S.add_mem hx.1 hy.1, fun i h =>
    by rw [Pi.add_apply,hx.2 i h,hy.2 i h,zero_add]⟩
  smul_mem' := fun k _ hx => ⟨S.smul_mem k hx.1,fun i h =>
    by rw [Pi.smul_apply,hx.2 i h,smul_zero]⟩

theorem fil_zero : fil S 0 = S :=
  le_antisymm (fun _ h => h.1) (fun _ h => ⟨h,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩)

theorem fil_end : fil S b = ⊥ := by
  apply le_bot_iff.mp
  intro v hv
  change v = 0
  exact funext fun i => hv.2 i i.isLt

theorem fil_succ (j : Fin b) : fil S (j.val+1) =
    fil S j.val ⊓ LinearMap.ker (LinearMap.proj j) := by
  ext w
  constructor
  · intro h
    exact ⟨⟨h.1,fun i hi => h.2 i (by omega)⟩,LinearMap.mem_ker.mpr (h.2 j (by omega))⟩
  · intro h
    refine ⟨h.1.1,fun i hi => ?_⟩
    by_cases e : i = j
    · subst i
      exact LinearMap.mem_ker.mp h.2
    exact h.1.2 i (by omega)

def graded (S : Submodule K (Fin b → V)) : Submodule K (Fin b → V) :=
  Submodule.pi Set.univ fun j => column (fil S j.val) j

theorem mem_graded (x : Fin b → V) :
    x ∈ graded S ↔ ∀ j, ∃ w : Fin b → V, w ∈ S ∧
      (∀ i : Fin b, i.val < j.val → w i = 0) ∧ w j = x j := by
  constructor
  · intro h j
    obtain ⟨w,hw,e⟩ := Submodule.mem_map.mp (Submodule.mem_pi.mp h j trivial)
    exact ⟨w,hw.1,hw.2,e⟩
  · intro h
    apply Submodule.mem_pi.mpr
    intro j _
    obtain ⟨w,hw,hz,he⟩ := h j
    exact Submodule.mem_map.mpr ⟨w,⟨hw,hz⟩,he⟩

theorem graded_split : Split (graded S) := by
  intro x hx j
  apply (mem_graded S _).mpr
  intro i
  by_cases e : i = j
  · subst i
    rw [Pi.single_eq_same]
    exact (mem_graded S x).mp hx j
  · rw [Pi.single_eq_of_ne e]
    exact ⟨0,S.zero_mem,fun _ _ => rfl,rfl⟩

theorem graded_single (j : Fin b) (x : V)
    (hx : (Pi.single j x : Fin b → V) ∈ S) :
    (Pi.single j x : Fin b → V) ∈ graded S := by
  apply (mem_graded S _).mpr
  intro i
  by_cases e : i = j
  · subst i
    exact ⟨_,hx,fun k hk => Pi.single_eq_of_ne (by omega : k ≠ j) _,rfl⟩
  · rw [Pi.single_eq_of_ne e]
    exact ⟨0,S.zero_mem,fun _ _ => rfl,rfl⟩

theorem graded_column (j : Fin b) : column (graded S) j = column (fil S j.val) j := by
  apply le_antisymm
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_pi.mp hw j trivial
  · intro x hx
    refine Submodule.mem_map.mpr ⟨Pi.single j x,?_, Pi.single_eq_same _ _⟩
    apply Submodule.mem_pi.mpr
    intro i _
    by_cases e : i = j
    · subst i; rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne e]; exact Submodule.zero_mem _

variable [FiniteDimensional K V]

theorem fil_dimension (j : Fin b) :
    finrank K (column (graded S) j) + finrank K (fil S (j.val+1)) =
      finrank K (fil S j.val) := by
  have h := ((LinearMap.proj j).domRestrict (fil S j.val)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← (fil S j.val).finrank_map_subtype_eq,Submodule.map_comap_subtype] at h
  rw [graded_column,fil_succ]
  exact h

theorem graded_dimension : finrank K (graded S) = finrank K S := by
  rw [← split_dimension _ (graded_split S)]
  let f (i : ℕ) := (finrank K (fil S i) : ℤ)
  have h (j : Fin b) : (finrank K (column (graded S) j) : ℤ) = f j.val - f (j.val+1) :=
    eq_sub_iff_add_eq.mpr (by unfold f; exact_mod_cast fil_dimension S j)
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sum]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => f i - f (i+1)), Finset.sum_range_sub']
  unfold f
  rw [fil_zero S, fil_end S]
  simp

#print axioms graded_split
#print axioms graded_single
#print axioms graded_dimension
end
end RectangularH3.FortyEight
