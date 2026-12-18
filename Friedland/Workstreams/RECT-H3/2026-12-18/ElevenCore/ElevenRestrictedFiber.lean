import ElevenPolynomialGraphFiber

namespace RectangularH3.ElevenCore

/-- Extract an exact fiber from a local image, retaining all source
neighborhood conditions. -/
theorem restricted_fiber_of_local_image
    {U A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Zero A] [Zero B]
    (f : U × B → A) (W : Set (U × B))
    (h : (fun p : U × B => (f p,p.2)) '' W ∈
      𝓝 ((0 : A),(0 : B))) :
    {b : B | ∃ u : U, (u,b) ∈ W ∧ f (u,b) = 0} ∈ 𝓝 (0 : B) := by
  have hc : Continuous (fun b : B => ((0 : A),b)) :=
    continuous_const.prodMk continuous_id
  have hh := hc.continuousAt.preimage_mem_nhds h
  apply Filter.mem_of_superset hh
  rintro b ⟨⟨u,v⟩,hw,he⟩
  have hv : v = b := congrArg Prod.snd he
  subst v
  exact ⟨u,hw,congrArg Prod.fst he⟩

/-- A finite family of nonzero continuous minors remains nonzero
on a common neighborhood. -/
theorem finite_minors_neighborhood
    {U J : Type*} [TopologicalSpace U] [Fintype J]
    (f : J → U → ℂ) (x : U)
    (hc : ∀ j, ContinuousAt (f j) x)
    (hn : ∀ j, f j x ≠ 0) :
    {y : U | ∀ j, f j y ≠ 0} ∈ 𝓝 x := by
  classical
  have h : ∀ j, ∀ᶠ y in 𝓝 x, f j y ≠ 0 := by
    intro j
    exact (hc j).preimage_mem_nhds
      (isOpen_ne continuous_id continuous_const |>.mem_nhds (hn j))
  exact Filter.eventually_all.mpr h

theorem restricted_fiber_preserves_minors
    {U A B J : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Zero A] [Zero B]
    (f : U × B → A) (W : Set (U × B))
    (m : J → U → ℂ)
    (hw : ∀ p ∈ W, ∀ j, m j p.1 ≠ 0)
    (h : (fun p : U × B => (f p,p.2)) '' W ∈
      𝓝 ((0 : A),(0 : B))) :
    {b : B | ∃ u : U, f (u,b) = 0 ∧ ∀ j, m j u ≠ 0} ∈ 𝓝 (0 : B) := by
  apply Filter.mem_of_superset (restricted_fiber_of_local_image f W h)
  rintro b ⟨u,hu,hf⟩
  exact ⟨u,hf,hw (u,b) hu⟩

#print axioms restricted_fiber_preserves_minors

end RectangularH3.ElevenCore
