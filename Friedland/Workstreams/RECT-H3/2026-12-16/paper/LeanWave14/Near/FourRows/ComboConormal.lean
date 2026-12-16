import ComboMark
import GConormal

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section
variable {P D A C : Type*} [Fintype P] [Fintype D] [DecidableEq P]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

theorem g_combo_conormal (F : Probes ℂ A (P → ℂ) C)
    {g0 g1 h0 h1 : A} (I : P → C) (W : D → C) (Z : Option P → C)
    (m : Option P → D → ℂ) (lam : P → ℂ) (s : Option P → ℂ)
    (hLam : Function.Injective lam) (hs : Function.Injective s)
    (v : SharedVar P → ℂ) (hg : ComboKills m s lam v)
    (aI : Annihilates F (fun p => g1+lam p • g0) pAxis I)
    (aJ : Annihilates F (fun j => h0+s j • h1+sharedV v j • g0) (sharedRel v) Z)
    (hz : ∀ j, Z j - (∑ k, m j k • W k) ∈ Submodule.span ℂ (Set.range I))
    (htop : Submodule.span ℂ (Set.range I ∪ Set.range W) = ⊤) :
    (∀ y z, F g0 y z = 0) ∧ (∀ y z, F g1 y z = 0) := by
  have hi := plane_pivot_span F hLam aI p_axis_span
  let f : D × P → ℂ := fun (k,p) => F g0 (pAxis p) (W k)
  have eqMark (j : Option P) (p : P) :
      F g0 (pAxis p) (Z j) = markAt m j f p := by
    calc
      _ = F g0 (pAxis p) (∑ k, m j k • W k) :=
        sub_eq_zero.mp (by simpa using (hi (pAxis p) _ (hz j)).1)
      _ = _ := by simp [markAt,f]
  have radial (p : P) (z : C) : F g1 (pAxis p) z = -(lam p * F g0 (pAxis p) z) :=
    radial_coordinate F aI p z
  have sumY : ∑ j, (1 : ℂ) • sharedRel v j = 0 := by
    funext p
    simpa [Finset.sum_apply] using shared_relation v p
  have hzF : f=0 := by
    apply hg f
    · intro j
      have h := aJ.armA j g0
      rw [swap_apply] at h
      simpa [markFirst,eqMark j] using h
    · intro j
      have h := aJ.armA j g1
      rw [swap_apply] at h
      simp only [sharedDot,radial,eqMark j,mul_neg] at h
      simpa [markSecond,sharedDot,mul_left_comm,mul_comm,mul_assoc] using h
    · intro j
      have h := honest_velocity F hs aJ (fun _ => 1) sumY j
      simp only [←sub_smul,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
      unfold markThird
      refine (Finset.sum_congr rfl (fun j' _ => ?_)).trans h
      rw [swap_apply]
      simp [eqMark j,div_eq_mul_inv]
      ring
  have hmain (y : P → ℂ) (z : C) : F g0 y z=0 := by
    have hz' : z ∈ Submodule.span ℂ (Set.range I ∪ Set.range W) := by
      rw [htop]; exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz'
    · rintro z (⟨i,rfl⟩ | ⟨k,rfl⟩)
      · exact (hi y _ (Submodule.subset_span ⟨i,rfl⟩)).1
      · rw [swap_apply]
        have H (p : P) : F g0 (pAxis p) (W k) = 0 := congrFun hzF (k,p)
        simp [sharedDot,H]
    · simp
    · intro x y _ _ hx hy
      simp [hx,hy]
    · intro r x _ hx
      simp [hx]
  exact ⟨hmain,erase_second_pivot F aI p_axis_span hmain⟩

#print axioms g_combo_conormal
end
end RectangularH3.OneSided
