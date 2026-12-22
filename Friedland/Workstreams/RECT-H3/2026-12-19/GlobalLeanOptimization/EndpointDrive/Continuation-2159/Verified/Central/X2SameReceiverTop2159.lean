import X2PhysicalProjectionAlign2033

namespace RectangularH3.X2
open LinearMap

variable {K H Top Tail F V : Type*} [Field K]
  [AddCommGroup H] [Module K H] [AddCommGroup Top] [Module K Top]
  [AddCommGroup Tail] [Module K Tail] [AddCommGroup F] [Module K F]
  [AddCommGroup V] [Module K V]

/-- With SY fixed by the finite physical witness family, changing the
actual g frame within the same Ug to fit its source/outgoing banks
does not invalidate the pivot. The actual original P_g is identified
with the new normalized quotient, not a free choice of projection. -/
theorem x2_same_receiver_top_and_quot2159
    (SY : H ≃ₗ[K] Top × Tail) (Jref Jg : F →ₗ[K] H)
    (hRef : Function.Bijective (frameTop0203 SY Jref))
    (hJg : Function.Injective Jg) (hU : Jref.range=Jg.range)
    (Pg : H→ₗ[K] V) (hPg : Function.Surjective Pg) (hKer : Pg.ker=Jref.range) :
    ∃ hp : Function.Bijective (frameTop0203 SY Jg),
      ∃ A : Tail ≃ₗ[K] V, A.toLinearMap.comp (actualNormalizedQuot0203 SY Jg hp)=Pg := by
  have hp : Function.Bijective (frameTop0203 SY Jg) := by
    constructor
    · intro x y hxy
      have hx : Jg x ∈ Jref.range := hU.symm ▸ (show Jg x ∈ Jg.range from ⟨x,rfl⟩)
      have hy : Jg y ∈ Jref.range := hU.symm ▸ (show Jg y ∈ Jg.range from ⟨y,rfl⟩)
      obtain ⟨x',hx⟩ := hx
      obtain ⟨y',hy⟩ := hy
      have hh : frameTop0203 SY Jref x'=frameTop0203 SY Jref y' := by
        change (SY (Jref x')).1=(SY (Jref y')).1
        rw [hx,hy]
        exact hxy
      exact hJg (hx.symm.trans ((congrArg Jref (hRef.1 hh)).trans hy))
    · intro z
      obtain ⟨x,hx⟩ := hRef.2 z
      have hMem : Jref x ∈ Jg.range := hU ▸ (show Jref x ∈ Jref.range from ⟨x,rfl⟩)
      obtain ⟨y,hy⟩ := hMem
      refine ⟨y,?_⟩
      change (SY (Jg y)).1=z
      rw [hy]
      exact hx
  exact ⟨hp,x2_physical_projection_align2033 SY Jg hp Pg hPg (hKer.trans hU)⟩

#print axioms x2_same_receiver_top_and_quot2159
end RectangularH3.X2
