import X2JointFrameAvoidance0245
import X2OntoRefinement0245

namespace RectangularH3.X2
open Submodule Module LinearMap
variable {k E H V : Type*} [Field k] [Infinite k]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [AddCommGroup V] [Module k V]

omit [Infinite k] [FiniteDimensional k E] [FiniteDimensional k H] in
private theorem literal_pullback_incidence_0245
    (J : E →ₗ[k] H) (O : Submodule k H) (hJ : Function.Injective J)
    (hO : LinearMap.range J ≤ O) (S : Submodule k E) (P : Submodule k H)
    (hP : P ⊓ O = S.map J) :
    LinearMap.ker (P.mkQ.comp J) = S := by
  ext x
  constructor
  · intro hx
    have hPx : J x ∈ P := by
      rw [← P.ker_mkQ]
      exact hx
    have hh : J x ∈ P ⊓ O := ⟨hPx,hO ⟨x,rfl⟩⟩
    rw [hP] at hh
    obtain ⟨y,hy,he⟩ := hh
    exact hJ he ▸ hy
  · intro hx
    have hh : J x ∈ P ⊓ O := by rw [hP]; exact ⟨x,hx,rfl⟩
    have hPx : J x ∈ P := hh.1
    rw [← P.ker_mkQ] at hPx
    exact hPx

omit [FiniteDimensional k E] in
private theorem fixed_owner_choose_one_incidence_0245
    (O : Submodule k H) (J : E →ₗ[k] H)
    (hJ : Function.Injective J) (hO : LinearMap.range J ≤ O) (S : Submodule k E) (d : ℕ)
    (hSd : finrank k S ≤ d)
    (hCap : finrank k O + (d-finrank k S) ≤ finrank k H) :
    ∃ P : Submodule k H, finrank k P = d ∧ P ⊓ O = S.map J ∧
      LinearMap.ker (P.mkQ.comp J) = S := by
  have hSO : S.map J ≤ O := Submodule.map_le_iff_le_comap.mpr
    (fun x _ => hO ⟨x,rfl⟩)
  have hSd' : finrank k (S.map J) = finrank k S := by
    have he : LinearMap.range (J.comp S.subtype) = S.map J := by
      rw [LinearMap.range_comp,range_subtype]
    have hJ' : Function.Injective (J.comp S.subtype) := by
      intro x y h
      exact Subtype.ext (hJ h)
    rw [←he,LinearMap.finrank_range_of_inj hJ']
  have h := extend_prescribed_intersections_0245 (S.map J)
    (fun _ : Unit => O) (d-finrank k S) (fun _ => by rwa [sup_of_le_right hSO])
  obtain ⟨P,_,hPd,hP⟩ := h
  have hEq := hP ()
  rw [inf_of_le_left hSO] at hEq
  exact ⟨P,by omega,hEq,literal_pullback_incidence_0245 J O hJ hO S P hEq⟩

/-- Fix the actual owner and receiver projection first. Lift the same
onto Y to that owner, and realize both additional owner intersections
without changing this frame or Y. The outgoing projections are exactly
the quotients by the two chosen physical owner planes. -/
theorem same_actual_Y_and_owner_intersections_0245
    (O : Submodule k H) (Pg : H →ₗ[k] V) (Y : E →ₗ[k] V)
    (W N : Submodule k E) (dNext dOut : ℕ)
    (hY : Function.Surjective Y) (hPg : Function.Surjective (Pg.comp O.subtype))
    (hDim : finrank k O = finrank k E)
    (hW : finrank k W ≤ dNext) (hN : finrank k N ≤ dOut)
    (hNext : finrank k O + (dNext-finrank k W) ≤ finrank k H)
    (hOut : finrank k O + (dOut-finrank k N) ≤ finrank k H) :
    ∃ (Ψ : E ≃ₗ[k] O) (Next Out : Submodule k H),
      let J := O.subtype.comp Ψ.toLinearMap
      Pg.comp J = Y ∧ finrank k Next = dNext ∧ finrank k Out = dOut ∧
      Next ⊓ O = W.map J ∧ Out ⊓ O = N.map J ∧
      LinearMap.ker (Next.mkQ.comp J) = W ∧ LinearMap.ker (Out.mkQ.comp J) = N := by
  obtain ⟨Ψ,hΨ⟩ := fixed_owner_frame_lift_0245 Y (Pg.comp O.subtype) hY hPg hDim
  let J := O.subtype.comp Ψ.toLinearMap
  have hJ : Function.Injective J := Subtype.val_injective.comp Ψ.injective
  have hO : LinearMap.range J ≤ O := by
    rintro x ⟨u,rfl⟩
    exact (Ψ u).2
  obtain ⟨Next,hNd,hNi,hNk⟩ := fixed_owner_choose_one_incidence_0245 O J hJ hO W dNext hW hNext
  obtain ⟨Out,hOd,hOi,hOk⟩ := fixed_owner_choose_one_incidence_0245 O J hJ hO N dOut hN hOut
  exact ⟨Ψ,Next,Out,hΨ,
    hNd,hOd,hNi,hOi,hNk,hOk⟩

end RectangularH3.X2
#print axioms RectangularH3.X2.same_actual_Y_and_owner_intersections_0245
