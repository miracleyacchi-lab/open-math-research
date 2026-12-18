import ElevenChartFirstOrder

namespace RectangularH3.ElevenCore

/-- Local openness of the joint incidence/chart map implies local
realization of chart coordinates on the exact incidence fiber. -/
theorem fiber_chart_neighborhood
    {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] [Zero A]
    (f : X → A) (g : X → B) (x : X)
    (hf : f x = 0)
    (hopen : Set.range (fun y => (f y,g y)) ∈ 𝓝 (f x,g x)) :
    {b : B | ∃ y : X, f y = 0 ∧ g y = b} ∈ 𝓝 (g x) := by
  have hc : Continuous (fun b : B => ((0 : A),b)) :=
    continuous_const.prodMk continuous_id
  have hh := hc.continuousAt (x := g x)
  rw [hf] at hopen
  have hp := hh.preimage_mem_nhds hopen
  apply Filter.mem_of_superset hp
  intro b hb
  obtain ⟨y,hy⟩ := hb
  exact ⟨y,congrArg Prod.fst hy,congrArg Prod.snd hy⟩

/-- A local realization set intersects every dense open subset of the
chart. This is the exact topological step needed for generic conditions. -/
theorem realization_meets_dense_open
    {B : Type*} [TopologicalSpace B]
    (R U : Set B) (b : B) (hR : R ∈ 𝓝 b)
    (hU : Dense U) : (R ∩ U).Nonempty := by
  obtain ⟨O,hOR,hO,hb⟩ := mem_nhds_iff.mp hR
  have hn : O.Nonempty := ⟨b,hb⟩
  obtain ⟨z,hzO,hzU⟩ := hU.inter_open_nonempty O hO hn
  exact ⟨z,hOR hzO,hzU⟩

#print axioms fiber_chart_neighborhood
#print axioms realization_meets_dense_open

end RectangularH3.ElevenCore
