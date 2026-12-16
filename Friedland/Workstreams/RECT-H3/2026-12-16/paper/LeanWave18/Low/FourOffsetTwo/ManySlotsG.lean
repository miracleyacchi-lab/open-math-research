import ManySlotsMark

/-! Each transfer row is an actual velocity identity, once per relation.
An ordinary receiver sees all masks; a spare sees its own mask only. -/
namespace RectangularH3.OneSided.Many
open scoped BigOperators
noncomputable section
variable {m : ℕ} {P A C : Type*} [Fintype P] [DecidableEq P]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

theorem g_slots (F : Probes ℂ A (P → ℂ) C)
    {g0 g1 h0 h1 : A} (I : P → C) (W : Bucket m → C) (Z : Labels P m → C)
    (marks : Labels P m → Bucket m) (lam : P → ℂ) (s : Option P → ℂ)
    (hLam : Function.Injective lam) (hs : Function.Injective s)
    (g : P → Fin m) (v : SharedVar P → ℂ)
    (hg : ∀ k, SlotClears g marks k s lam v)
    (aI : Annihilates F (fun p => g1+lam p • g0) pAxis I)
    (aJ : Annihilates F (fun j => h0+s (forget j) • h1+sharedV v (forget j) • g0) (middle g v) Z)
    (hz : ∀ j, Z j - W (marks j) ∈ Submodule.span ℂ (Set.range I))
    (htop : Submodule.span ℂ (Set.range I ∪ Set.range W) = ⊤) :
    (∀ y z, F g0 y z = 0) ∧ (∀ y z, F g1 y z = 0) := by
  have hi := plane_pivot_span F hLam aI p_axis_span
  have eqMark (d : Fin m) (k : Bucket m) (i : Option P) (hk : marks (pick d i)=k)
      (a : P → ℂ) : F g0 a ((Z ∘ pick d) i) = F g0 a (W k) :=
    sub_eq_zero.mp (by simpa [hk] using (hi a _ (hz (pick d i))).1)
  have radial (p : P) (z : C) : F g1 (pAxis p) z = -(lam p * F g0 (pAxis p) z) :=
    radial_coordinate F aI p z
  have sumY (d : Fin m) : ∑ j, (1 : ℂ) • sharedRel (mask g d v) j = 0 := by
    funext p
    simpa [Finset.sum_apply] using shared_relation (mask g d v) p
  have mark (k : Bucket m) : ∀ p, F g0 (pAxis p) (W k)=0 := by
    let f : P → ℂ := fun p => F g0 (pAxis p) (W k)
    suffices f=0 from congrFun this
    apply hg k f
    · intro d i hk
      have h := (restrict_mask F aJ d).armA i g0
      rw [eqMark d k i hk,swap_apply] at h
      exact h
    · intro d i hk
      have h := (restrict_mask F aJ d).armA i g1
      rw [swap_apply] at h
      simp only [sharedDot,radial,eqMark d k i hk,mul_neg] at h
      simpa [markSecond,sharedDot,f,mul_left_comm,mul_comm,mul_assoc] using h
    · intro d i hk
      have h := honest_velocity F hs (restrict_mask F aJ d) (fun _ => 1) (sumY d) i
      simp only [←sub_smul,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
      unfold markThird
      refine (Finset.sum_congr rfl (fun j' _ => ?_)).trans h
      rw [eqMark d k i hk,swap_apply]
      simp [f,div_eq_mul_inv]
      ring
  have hmain (y : P → ℂ) (z : C) : F g0 y z=0 := by
    have hz' : z ∈ Submodule.span ℂ (Set.range I ∪ Set.range W) := by
      rw [htop]; exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz'
    · rintro z (⟨i,rfl⟩ | ⟨k,rfl⟩)
      · exact (hi y _ (Submodule.subset_span ⟨i,rfl⟩)).1
      · rw [swap_apply]
        simp [sharedDot,mark]
    · simp
    · intro x y _ _ hx hy
      simp [hx,hy]
    · intro r x _ hx
      simp [hx]
  exact ⟨hmain,erase_second_pivot F aI p_axis_span hmain⟩

#print axioms g_slots
end
end RectangularH3.OneSided.Many
