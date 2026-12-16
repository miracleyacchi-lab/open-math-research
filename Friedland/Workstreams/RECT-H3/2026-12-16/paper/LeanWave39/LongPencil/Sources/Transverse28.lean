import ProjectedMarks28

/-! The tangent at each owner intersects the total marked radial span
    precisely along that owner's own radial line. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b r : ℕ}

def screen28 (z : Marks25 r a b → ℂ) (i : Fin r) (x : Fin a) (y : Fin b) :
    (Fin b → Fin a → ℂ) →ₗ[ℂ] (Other28 y × Other28 x → ℂ) where
  toFun v p :=
    z (i,.inr y) * z (i,.inl x) * v p.1.val p.2.val -
    z (i,.inr p.1.val) * z (i,.inl x) * v y p.2.val -
    z (i,.inr y) * z (i,.inl p.2.val) * v p.1.val x +
    z (i,.inr p.1.val) * z (i,.inl p.2.val) * v y x
  map_add' u v := by
    funext p
    simp only [Pi.add_apply]
    ring
  map_smul' u v := by
    funext p
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem screen_pair28 (z : Marks25 r a b → ℂ) (i : Fin r) (x : Fin a) (y : Fin b)
    (v) (hv : v ∈ LinearMap.range (pairMap28 z i)) : screen28 z i x y v = 0 := by
  obtain ⟨u,rfl⟩ := hv
  funext p
  simp [screen28,pairMap28]
  ring

theorem screen_row28 (z : Marks25 r a b → ℂ) (i : Fin r) (x : Fin a) (y : Fin b)
    (l : Other28 i) :
    screen28 z i x y (Radial25 z l.val) =
      (Gale.radM.map (eval (eval z ∘ projectedMarks28 i x y))) l := by
  funext p
  simp [screen28,Radial25,Gale.radM,projectedMarks28]
  ring

theorem projected_independent28 (z : Marks25 r a b → ℂ) (i : Fin r) (x : Fin a) (y : Fin b)
    (hz : Function.Surjective (Gale.radM.map (eval (eval z ∘ projectedMarks28 i x y))).mulVec) :
    LinearIndependent ℂ (fun l : Other28 i => screen28 z i x y (Radial25 z l.val)) := by
  classical
  let M := (Gale.radM.map (eval (eval z ∘ projectedMarks28 i x y)))
  simp_rw [screen_row28]
  apply LinearIndependent.of_comp (dotProductBilin ℂ ℂ)
  change LinearIndependent ℂ (fun l => asForm (M l))
  rw [Fintype.linearIndependent_iff]
  intro d hd l
  obtain ⟨u,hu⟩ := hz (Pi.single l 1)
  have he : (∑ j, d j • asForm (M j)) u = 0 := by rw [hd]; rfl
  rw [LinearMap.sum_apply] at he
  have hv (j) : asForm (M j) u =
      (Pi.single l (1 : ℂ) : Other28 i → ℂ) j := congrFun hu j
  simpa [LinearMap.smul_apply,hv,Pi.single_apply] using he

theorem pair_radial28 (z : Marks25 r a b → ℂ) (i : Fin r) :
    Radial25 z i ∈ LinearMap.range (pairMap28 z i) := by
  refine ⟨(fun k => z (i,Sum.inl k),0),?_⟩
  funext j k
  simp [pairMap28,Radial25]

theorem transverse28 (i : Fin r) (x : Fin a) (y : Fin b) (h : r-1 ≤ (a-1)*(b-1)) :
    Contact.Generic (fun z : Marks25 r a b → ℂ =>
      LinearMap.range (pairMap28 z i) ⊓ Submodule.span ℂ (Set.range (Radial25 z)) =
        Submodule.span ℂ {Radial25 z i}) := by
  apply (projected_generic28 i x y h).mono
  intro z hz
  let U := Submodule.span ℂ {Radial25 z i}
  let V := Submodule.span ℂ (Set.range (fun l : Other28 i => Radial25 z l.val))
  let T := LinearMap.range (pairMap28 z i)
  have ht : U ≤ T := (Submodule.span_singleton_le_iff_mem _ _).mpr (pair_radial28 z i)
  have hd : Submodule.span ℂ (Set.range (Radial25 z)) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    by_cases hl : l = i
    · subst l
      exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨l,hl⟩,rfl⟩)
  apply le_antisymm _ (le_inf ht ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (Submodule.subset_span (Set.mem_range_self i))))
  intro v hv
  obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp (hd hv.2)
  have ew : w ∈ T := by
    have hp : u + w ∈ T := he.symm ▸ hv.1
    exact (T.add_mem_iff_right (ht hu)).mp hp
  obtain ⟨d,hd'⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  have eq := screen_pair28 z i x y w ew
  rw [← hd',map_sum] at eq
  simp only [map_smul] at eq
  have hz' := Fintype.linearIndependent_iff.mp (projected_independent28 z i x y hz) d eq
  rw [← he,← hd']
  simpa only [hz',zero_smul,Finset.sum_const_zero,add_zero] using hu

#print axioms screen_pair28
#print axioms screen_row28
#print axioms projected_independent28
#print axioms pair_radial28
#print axioms transverse28
end
end RectangularH3.FortyEight
