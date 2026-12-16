import WeightedMark

/-! Each transfer row is an actual velocity identity, once per relation.
An ordinary receiver sees all masks; a spare sees its own mask only. -/
namespace RectangularH3.OneSided.Many.Weighted
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {m : ℕ} {P A C D : Type*} {U : D → Type*} [∀ d, Fintype (U d)] [Fintype P] [DecidableEq P]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

theorem g_mixed (F : Probes ℂ A (P → ℂ) C)
    {g0 g1 h0 h1 : A} (I : P → C) (W : Bucket m → C) (Z : Labels P m → C)
    (tag : Tags P D m) (weight : Weight P (Bucket m) m)
    (idx : ∀ d, U d ↪ Bucket m)
    (cover : ∀ k, ∃ d u, idx d u=k)
    (support : ∀ j d, tag j=d → ∀ k ∉ Set.range (idx d), weight j k=0) (lam : P → ℂ) (s : Option P → ℂ)
    (hLam : Function.Injective lam) (hs : Function.Injective s)
    (g : P → Fin m) (v : SharedVar P → ℂ)
    (hg : ∀ k, Kills g tag (fun j u => weight j (idx k u)) k s lam v)
    (aI : Annihilates F (fun p => g1+lam p • g0) pAxis I)
    (aJ : Annihilates F (fun j => h0+s (forget j) • h1+sharedV v (forget j) • g0) (middle g v) Z)
    (hz : ∀ j, Z j - (∑ u, weight j u • W u) ∈ Submodule.span ℂ (Set.range I))
    (htop : Submodule.span ℂ (Set.range I ∪ Set.range W) = ⊤) :
    (∀ y z, F g0 y z = 0) ∧ (∀ y z, F g1 y z = 0) := by
  have hi := plane_pivot_span F hLam aI p_axis_span
  let f (k : D) : U k × P → ℂ := fun (u,p) => F g0 (pAxis p) (W (idx k u))
  have eqMark (d : Fin m) (k : D) (i : Option P) (hk : tag (pick d i)=k)
      (p : P) : F g0 (pAxis p) ((Z ∘ pick d) i) = mix (fun j u => weight j (idx k u)) (pick d i) (f k) p := by
    have hh := (hi (pAxis p) _ (hz (pick d i))).1
    rw [map_sub] at hh
    have he : (∑ u, weight (pick d i) u • W u) =
        ∑ u : U k, weight (pick d i) (idx k u) • W (idx k u) := by
      symm
      refine Fintype.sum_of_injective _ (idx k).injective _ _ ?_ (fun _ => rfl)
      intro j hj
      rw [support (pick d i) k hk j hj,zero_smul]
    exact (sub_eq_zero.mp hh).trans (by rw [he]; simp [mix,f])
  have radial (p : P) (z : C) : F g1 (pAxis p) z = -(lam p * F g0 (pAxis p) z) :=
    radial_coordinate F aI p z
  have sumY (d : Fin m) : ∑ j, (1 : ℂ) • sharedRel (mask g d v) j = 0 := by
    funext p
    simpa [Finset.sum_apply] using shared_relation (mask g d v) p
  have mark (k : D) : f k=0 := by
    apply hg k (f k)
    · intro d i hk
      have h := (restrict_mask F aJ d).armA i g0
      rw [swap_apply] at h
      simp only [eqMark d k i hk] at h
      exact h
    · intro d i hk
      have h := (restrict_mask F aJ d).armA i g1
      rw [swap_apply] at h
      simp only [sharedDot,radial,eqMark d k i hk,mul_neg] at h
      simpa [markSecond,sharedDot,mul_left_comm,mul_comm,mul_assoc] using h
    · intro d i hk
      have h := honest_velocity F hs (restrict_mask F aJ d) (fun _ => 1) (sumY d) i
      simp only [←sub_smul,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
      unfold markThird
      refine (Finset.sum_congr rfl (fun j' _ => ?_)).trans h
      rw [swap_apply]
      simp only [eqMark d k i hk]
      simp [div_eq_mul_inv]
      ring
  have hmain (y : P → ℂ) (z : C) : F g0 y z=0 := by
    have hz' : z ∈ Submodule.span ℂ (Set.range I ∪ Set.range W) := by
      rw [htop]; exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz'
    · rintro z (⟨i,rfl⟩ | ⟨k,rfl⟩)
      · exact (hi y _ (Submodule.subset_span ⟨i,rfl⟩)).1
      · rw [swap_apply]
        obtain ⟨d,u,rfl⟩ := cover k
        have h (p : P) : F g0 (pAxis p) (W (idx d u))=0 := congrFun (mark d) (u,p)
        simp [sharedDot,h]
    · simp
    · intro x y _ _ hx hy
      simp [hx,hy]
    · intro r x _ hx
      simp [hx]
  exact ⟨hmain,erase_second_pivot F aI p_axis_span hmain⟩

#print axioms g_mixed
end
end RectangularH3.OneSided.Many.Weighted
