import X2NormalizedQuotient0203
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace RectangularH3.X2
open LinearMap Module Submodule
variable {k H Top Tail E : Type*} [Field k]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [AddCommGroup Top] [Module k Top]
  [AddCommGroup Tail] [Module k Tail] [FiniteDimensional k Tail]
  [AddCommGroup E] [Module k E]

omit [FiniteDimensional k Tail] in
/-- Exact physical Ui for the already fixed SY and g-frame. Its
projection is the *actual normalized quotient*, not an independently
chosen linear map. The extra dimensions are chosen by extending the
range of a right inverse of this very quotient. -/
theorem x2_actual_receiver_plane0450
    (SY : H ≃ₗ[k] Top×Tail) (Jref : E→ₗ[k]H)
    (hTop : Function.Bijective (frameTop0203 SY Jref))
    (m : ℕ) (hlo : finrank k Tail≤m) (hhi : m≤finrank k H) :
    let P := actualNormalizedQuot0203 SY Jref hTop
    P.ker=Jref.range ∧
      ∃ Ui : Submodule k H, finrank k Ui=m ∧ Function.Surjective (P.comp Ui.subtype) := by
  intro P
  have hP : Function.Surjective P := actual_normalized_quot_onto0203 SY Jref hTop
  obtain ⟨L,hL⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hP)
  have hRI (x : Tail) : P (L x)=x := congrArg (fun f : Tail→ₗ[k] Tail=>f x) hL
  have hI : Function.Injective L := by
    intro x y h
    rw [←hRI x,←hRI y,h]
  have hR : finrank k L.range=finrank k Tail := LinearMap.finrank_range_of_inj hI
  have hExt (n : ℕ) : finrank k Tail+n≤finrank k H →
      ∃ Ui : Submodule k H, L.range≤Ui ∧ finrank k Ui=finrank k Tail+n := by
    induction n with
    | zero =>
      intro _
      exact ⟨L.range,le_rfl,by simpa using hR⟩
    | succ n ih =>
      intro h
      obtain ⟨U,hU,hd⟩ := ih (by omega)
      obtain ⟨v,hv⟩ := U.exists_of_finrank_lt (by omega)
      have hvU : v∉U := by
        simpa using hv (1:k) one_ne_zero
      refine ⟨U⊔span k {v},hU.trans le_sup_left,?_⟩
      rw [finrank_sup_span_singleton hvU,hd]
      omega
  obtain ⟨Ui,hLUi,hDim⟩ := hExt (m-finrank k Tail) (by omega)
  refine ⟨actual_normalized_quot_ker0203 SY Jref hTop,Ui,by omega,?_⟩
  intro y
  exact ⟨⟨L y,hLUi ⟨y,rfl⟩⟩,hRI y⟩
#print axioms x2_actual_receiver_plane0450
end RectangularH3.X2
