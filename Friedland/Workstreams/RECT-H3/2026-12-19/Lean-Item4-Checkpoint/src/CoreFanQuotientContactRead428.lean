import CoreFanActualTensorUpper417

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section

/-- Choose one linear readout of the contact radial quotient from
ambient coefficient vectors. On every actual radial-annihilating
first jet, its value is independent of the chosen contact lift. -/
theorem quotient_contact_read428 {a b : ℕ}
    (R S : Submodule ℂ (ActualPairForms417 a b)) :
    ∃ read : ActualPairForms417 a b →ₗ[ℂ] Module.Dual ℂ (S.map R.mkQ),
       (∀ g, dotProductEquiv ℂ (Fin a × Fin b) g∈S.dualAnnihilator → read g=0) ∧
       ∀ (g : ActualPairForms417 a b), (∀ w∈R, g ⬝ᵥ w=0) →
         ∀ (s : S), read g ⟨R.mkQ s.val,Submodule.mem_map_of_mem s.property⟩ = g ⬝ᵥ s.val := by
  let Q : S →ₗ[ℂ] S.map R.mkQ := (R.mkQ.comp S.subtype).codRestrict _
    (fun s => Submodule.mem_map_of_mem s.property)
  have hQ : Function.Surjective Q := by
    rintro ⟨q,s,hs,rfl⟩
    exact ⟨⟨s,hs⟩,rfl⟩
  obtain ⟨L,hL⟩ := Q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hQ)
  let read := L.dualMap.comp (actualContactRead417 S)
  refine ⟨read,?_ ,?_⟩
  · intro g hg
    apply LinearMap.ext
    intro q
    exact (Submodule.mem_dualAnnihilator _).mp hg _ (L q).property
  · intro g hg s
    let q : S.map R.mkQ := ⟨R.mkQ s.val,Submodule.mem_map_of_mem s.property⟩
    have hq : R.mkQ (L q).val=R.mkQ s.val :=
      congrArg Subtype.val (LinearMap.congr_fun hL q)
    have hs0 : (L q).val-s.val∈R := by
      have h : (L q).val-s.val∈ker R.mkQ :=
        LinearMap.mem_ker.mpr (by rw [map_sub,hq,sub_self])
      exact (show ker R.mkQ ≤ R by rw [Submodule.ker_mkQ]) h
    have H := hg _ hs0
    rw [dotProduct_sub,sub_eq_zero] at H
    exact H

#print axioms quotient_contact_read428
end
end RectangularH3.FortyEight.SmallWide
