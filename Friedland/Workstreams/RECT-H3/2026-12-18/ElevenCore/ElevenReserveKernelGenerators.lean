import ElevenReserveKernelSplit

namespace RectangularH3.ElevenCore

variable {X Y V : Type*} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]

theorem reserve_kernel_generators
    {I J : Type*}
    (F : X →ₗ[ℂ] V) (G : Y →ₗ[ℂ] V)
    (s : Y →ₗ[ℂ] X) (hs : ∀ y, F (s y) + G y = 0)
    (u : I → X) (hu : Submodule.span ℂ (Set.range u) = F.ker)
    (v : J → Y) (hv : Submodule.span ℂ (Set.range v) = ⊤) :
    Submodule.span ℂ (Set.range
      (Sum.elim (fun i => (u i, (0 : Y))) (fun j => (s (v j), v j)))) =
      (F.coprod G).ker := by
  classical
  let W := Submodule.span ℂ (Set.range
      (Sum.elim (fun i => (u i, (0 : Y))) (fun j => (s (v j), v j))))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl i =>
      have hi : u i ∈ F.ker := hu ▸ Submodule.subset_span (Set.mem_range_self i)
      change F (u i) + G 0 = 0
      simpa using hi
    | inr j => exact hs (v j)
  · rintro ⟨x,y⟩ h
    change F x + G y = 0 at h
    obtain ⟨k,hk,_⟩ := reserve_kernel_split F G s hs x y h
    let a : X →ₗ[ℂ] X × Y := LinearMap.inl ℂ X Y
    let b : Y →ₗ[ℂ] X × Y := s.prod (LinearMap.id)
    have ha : ∀ z ∈ F.ker, a z ∈ W := by
      rw [← hu]
      intro z hz
      apply Submodule.span_induction (p := fun z _ => a z ∈ W) _ _ _ _ hz
      · rintro _ ⟨i,rfl⟩
        exact Submodule.subset_span ⟨Sum.inl i,rfl⟩
      · simp
      · intro p q _ _ hp hq
        simpa using W.add_mem hp hq
      · intro c p _ hp
        simpa using W.smul_mem c hp
    have hb : ∀ z : Y, b z ∈ W := by
      intro z
      have hz : z ∈ Submodule.span ℂ (Set.range v) := by rw [hv]; trivial
      apply Submodule.span_induction (p := fun z _ => b z ∈ W) _ _ _ _ hz
      · rintro _ ⟨j,rfl⟩
        exact Submodule.subset_span ⟨Sum.inr j,rfl⟩
      · simp
      · intro p q _ _ hp hq
        simpa using W.add_mem hp hq
      · intro c p _ hp
        simpa using W.smul_mem c hp
    rw [hk]
    exact W.add_mem (ha k k.property) (hb y)

end RectangularH3.ElevenCore
