import X2ActualMassLabelsKernel1949
import X2NativeKernelFrame0203
import Mathlib.LinearAlgebra.LinearIndependent.Basic

namespace RectangularH3.X2
open scoped BigOperators
open Module Submodule LinearMap

/-- A real mass-stripe witness for the two original (77) diagonal guards.
The slope list is fixed to the actual long-rank slopes, not chosen on
a separate parameter space. Only the coefficient vectors are varied. -/
theorem x2_long_stripe_guard1520 {p e d r : ℕ} (hr : r≤d)
    (hbudget : 2*d-r≤p) (hgt : d<p)
    (s : Fin p⊕Fin e→ℂ) (s₀ s₁ : ℂ)
    (hs : Function.Injective s) (h0 : ∀ b : Fin p,s (.inl b)≠s₀)
    (h1 : ∀ b : Fin p,s (.inl b)≠s₁) (ha : s₀≠s₁) :
    let ds := fun b : Fin p => slopeDiagonal0113 s s₁ (.inl b)
    let d0 := fun b : Fin p => slopeDiagonal0113 s s₀ (.inl b)
    ∃ W : (Fin (d-r)⊕Fin r)→Fin p→ℂ,
      (∀ a,∑ b,W a b=0) ∧
      LinearIndependent ℂ (Sum.elim
        (fun (a : Fin (d-r)) b=>ds b*W (.inl a) b) W) ∧
      LinearIndependent ℂ (Sum.elim
        (fun (a : Fin (d-r)) b=>ds b*W (.inl a) b)
        (fun a b=>d0 b*W a b)) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro ds d0
  have hCap : d+(d-r)≤Fintype.card (Fin p⊕Fin e) := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨a,b,hb,_hb',N,_hN,hSN,hNW,hN0,_hNs⟩ :=
    actual_mass_labels_kernel1949 d r (d-r) hr
      (by simpa only [Fintype.card_fin] using hbudget)
      (by simpa only [Fintype.card_fin] using hgt) hCap le_rfl s s₀ s₁ hs h0 ha
  let W := massStripeW1352 (k:=ℂ) a b
  let WP : Fin (d-r)→Fin p→ℂ := fun a=>W (.inl a)
  have hLI : LinearIndependent ℂ W := mass_stripe_primary_independent1352 a b hb
  have hLIp : LinearIndependent ℂ WP := hLI.comp _ Sum.inl_injective
  let L := nativeBasicLift0203 (K:=ℂ) (B:=Fin p) (E:=Fin e)
  have hL : Function.Injective L := by
    intro x y h;funext a;exact congrFun h (.inl a)
  have hDiagInj (t : ℂ) (ht : ∀ b : Fin p,s (.inl b)≠t) :
      Function.Injective (coordinateDiagonal (fun b : Fin p=>slopeDiagonal0113 s t (.inl b))) := by
    intro x y h
    funext b
    apply mul_left_cancel₀ (inv_ne_zero (sub_ne_zero.mpr (ht b)))
    exact congrFun h b
  have hMap (t : ℂ) (v : Fin p→ℂ) :
      coordinateDiagonal (slopeDiagonal0113 s t) (L v)=
        L (coordinateDiagonal (fun b : Fin p=>slopeDiagonal0113 s t (.inl b)) v) := by
    funext l
    cases l
    · rfl
    · simp [L,nativeBasicLift0203,coordinateDiagonal]
  have hSpan {U : Type} (V : U→Fin p→ℂ) (t : ℂ) :
      (span ℂ (Set.range (L ∘ V))).map (coordinateDiagonal (slopeDiagonal0113 s t)) =
        span ℂ (Set.range (fun a=>L (coordinateDiagonal
          (fun b : Fin p=>slopeDiagonal0113 s t (.inl b)) (V a)))) := by
    rw [Submodule.map_span,←Set.range_comp]
    apply congrArg (span ℂ)
    apply congrArg Set.range
    funext a
    exact hMap t (V a)
  have hSW : span ℂ (Set.range (fun a : Fin (d-r)=>L (fun b=>ds b*WP a b)))≤N := by
    change span ℂ (Set.range (fun a : Fin (d-r)=>L (coordinateDiagonal ds (WP a))))≤N
    rw [show ds = (fun b : Fin p=>slopeDiagonal0113 s s₁ (.inl b)) from rfl, ←hSpan WP s₁]
    exact hSN
  have hNW' : Disjoint N (span ℂ (Set.range (L ∘ W))) := hNW
  have hNW0 : Disjoint N (span ℂ (Set.range (fun a : Fin (d-r)⊕Fin r=>L (fun b=>d0 b*W a b)))) := by
    change Disjoint N (span ℂ (Set.range (fun a=>L (coordinateDiagonal d0 (W a)))))
    rw [show d0 = (fun b : Fin p=>slopeDiagonal0113 s s₀ (.inl b)) from rfl, ←hSpan W s₀]
    exact disjoint_iff.mpr hN0
  have hSLI : LinearIndependent ℂ (fun a : Fin (d-r)=>L (fun b=>ds b*WP a b)) :=
    (hLIp.map' (coordinateDiagonal ds) (LinearMap.ker_eq_bot.mpr (hDiagInj s₁ h1))).map' L
      (LinearMap.ker_eq_bot.mpr hL)
  have hWLI : LinearIndependent ℂ (L ∘ W) := hLI.map' L (LinearMap.ker_eq_bot.mpr hL)
  have hW0LI : LinearIndependent ℂ (fun a : Fin (d-r)⊕Fin r=>L (fun b=>d0 b*W a b)) :=
    (hLI.map' (coordinateDiagonal d0) (LinearMap.ker_eq_bot.mpr (hDiagInj s₀ h0))).map' L
      (LinearMap.ker_eq_bot.mpr hL)
  refine ⟨W,?_ ,?_ ,?_⟩
  · intro a
    simp [W,massStripeW1352,Pi.single_apply,Finset.sum_sub_distrib,Finset.sum_ite_eq']
  · apply LinearIndependent.of_comp L
    have hRead : L ∘ Sum.elim (fun (a : Fin (d-r)) b=>ds b*W (.inl a) b) W =
      Sum.elim (fun (a : Fin (d-r))=>L (fun b=>ds b*WP a b)) (L ∘ W) := by
      funext i
      cases i <;> rfl
    rw [hRead]
    exact hSLI.sum_type hWLI (hNW'.mono_left hSW)
  · apply LinearIndependent.of_comp L
    have hRead : L ∘ Sum.elim (fun (a : Fin (d-r)) b=>ds b*W (.inl a) b)
        (fun a b=>d0 b*W a b) =
      Sum.elim (fun (a : Fin (d-r))=>L (fun b=>ds b*WP a b))
        (fun a=>L (fun b=>d0 b*W a b)) := by
      funext i
      cases i <;> rfl
    rw [hRead]
    exact hSLI.sum_type hW0LI (hNW0.mono_left hSW)

#print axioms x2_long_stripe_guard1520
end RectangularH3.X2
