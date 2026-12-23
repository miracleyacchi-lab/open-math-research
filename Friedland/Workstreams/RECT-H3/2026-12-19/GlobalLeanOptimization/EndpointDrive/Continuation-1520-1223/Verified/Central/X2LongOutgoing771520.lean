import X2NativeKernelFrame0203
import X2JointSource770245

namespace RectangularH3.X2
open Module Submodule LinearMap
open scoped BigOperators

/-- Apply the accepted extension of prescribed intersections to the
actual coefficient family and the actual two slope diagonals chosen
on the same long literal witness. This supplies the common N of (77),
not a second independent choice of W. The full label frame includes
all routine marks and the optional star. -/
theorem x2_long_outgoing_kernel771520
    {B Q E T R : Type} [Fintype B] [Fintype Q] [Fintype E]
    [Fintype T] [Fintype R] (W : T→B→ℂ) (sub : R↪T)
    (s : B⊕(Q⊕E)→ℂ) (s₀ s₁ : ℂ)
    (h0 : ∀ b : B,s (.inl b)≠s₀) (h1 : ∀ b : B,s (.inl b)≠s₁)
    (hS : LinearIndependent ℂ (Sum.elim
      (fun (a : R) b=>slopeDiagonal0113 s s₁ (.inl b)*W (sub a) b) W))
    (hS0 : LinearIndependent ℂ (Sum.elim
      (fun (a : R) b=>slopeDiagonal0113 s s₁ (.inl b)*W (sub a) b)
      (fun a b=>slopeDiagonal0113 s s₀ (.inl b)*W a b)))
    (m : ℕ) (hm : Fintype.card R≤m)
    (hCap : Fintype.card T+m≤Fintype.card (B⊕(Q⊕E))) :
    let L := nativeBasicLift0203 (K:=ℂ) (B:=B) (E:=Q⊕E)
    let U := span ℂ (Set.range (L ∘ W))
    let W0 := U.map (coordinateDiagonal (slopeDiagonal0113 s s₀))
    let Wstar := U.map (coordinateDiagonal (slopeDiagonal0113 s s₁))
    let S := (span ℂ (Set.range (L ∘ W ∘ sub))).map
      (coordinateDiagonal (slopeDiagonal0113 s s₁))
    ∃ N : Submodule ℂ ((B⊕(Q⊕E))→ℂ),
      finrank ℂ U=Fintype.card T ∧ finrank ℂ S=Fintype.card R ∧
      finrank ℂ W0=Fintype.card T ∧ finrank ℂ Wstar=Fintype.card T ∧
      finrank ℂ N=m ∧ S≤N ∧ Disjoint N U ∧ N⊓W0=⊥ ∧ N⊓Wstar=S := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro L U W0 Wstar S
  have hL : Function.Injective L := by
    intro x y h;funext a;exact congrFun h (.inl a)
  have hW : LinearIndependent ℂ W := (hS.comp _ Sum.inr_injective)
  have hWp : LinearIndependent ℂ (W ∘ sub) := hW.comp _ sub.injective
  let diag (t : ℂ) := coordinateDiagonal (fun b : B=>slopeDiagonal0113 s t (.inl b))
  have hDiag (t : ℂ) (ht : ∀ b : B,s (.inl b)≠t) : Function.Injective (diag t) := by
    intro x y h;funext b
    apply mul_left_cancel₀ (inv_ne_zero (sub_ne_zero.mpr (ht b)))
    exact congrFun h b
  have hMap (t : ℂ) (v : B→ℂ) :
      coordinateDiagonal (slopeDiagonal0113 s t) (L v)=L (diag t v) := by
    funext z
    cases z
    · rfl
    · simp [L,nativeBasicLift0203,coordinateDiagonal]
  have hSpan {D : Type} (V : D→B→ℂ) (t : ℂ) :
      (span ℂ (Set.range (L ∘ V))).map (coordinateDiagonal (slopeDiagonal0113 s t))=
        span ℂ (Set.range (L ∘ diag t ∘ V)) := by
    rw [Submodule.map_span,←Set.range_comp]
    apply congrArg (span ℂ)
    apply congrArg Set.range
    funext i
    exact hMap t (V i)
  have h0Eq : W0=span ℂ (Set.range (L ∘ diag s₀ ∘ W)) := hSpan W s₀
  have hsEq : Wstar=span ℂ (Set.range (L ∘ diag s₁ ∘ W)) := hSpan W s₁
  have hSEq : S=span ℂ (Set.range (L ∘ diag s₁ ∘ W ∘ sub)) := hSpan (W ∘ sub) s₁
  have hUd : finrank ℂ U=Fintype.card T := finrank_span_eq_card
    (hW.map' L (LinearMap.ker_eq_bot.mpr hL))
  have hW0d : finrank ℂ W0=Fintype.card T := by
    rw [h0Eq]
    exact finrank_span_eq_card ((hW.map' (diag s₀) (LinearMap.ker_eq_bot.mpr (hDiag s₀ h0))).map'
       L (LinearMap.ker_eq_bot.mpr hL))
  have hWsd : finrank ℂ Wstar=Fintype.card T := by
    rw [hsEq]
    exact finrank_span_eq_card ((hW.map' (diag s₁) (LinearMap.ker_eq_bot.mpr (hDiag s₁ h1))).map'
       L (LinearMap.ker_eq_bot.mpr hL))
  have hSd : finrank ℂ S=Fintype.card R := by
    rw [hSEq]
    exact finrank_span_eq_card ((hWp.map' (diag s₁) (LinearMap.ker_eq_bot.mpr (hDiag s₁ h1))).map'
       L (LinearMap.ker_eq_bot.mpr hL))
  have hSW : S≤Wstar := by
    rw [hSEq,hsEq]
    apply span_mono
    rintro x ⟨a,rfl⟩
    exact ⟨sub a,rfl⟩
  have hSU : Disjoint S U := by
    rw [hSEq]
    change Disjoint _ (span ℂ (Set.range (L ∘ W)))
    exact (linearIndependent_sum.mp (hS.map' L (LinearMap.ker_eq_bot.mpr hL))).2.2
  have hS0W : Disjoint S W0 := by
    rw [hSEq,h0Eq]
    exact (linearIndependent_sum.mp (hS0.map' L (LinearMap.ker_eq_bot.mpr hL))).2.2
  have hC : Fintype.card T+m≤finrank ℂ ((B⊕(Q⊕E))→ℂ) := by
    simpa only [Module.finrank_fintype_fun_eq_card] using hCap
  obtain ⟨N,hN⟩:=
    select_outgoing_kernel_77_0245 U W0 Wstar S m hSW hSU hS0W
      (by rw [hUd];exact hC) (by rw [hW0d];exact hC) (by rw [hWsd];exact hC)
      (by rw [hSd];exact hm)
  exact ⟨N,hUd,hSd,hW0d,hWsd,hN⟩

#print axioms x2_long_outgoing_kernel771520
end RectangularH3.X2
