import X2RetainedBasicBasis1818

namespace RectangularH3.X2
open Module LinearMap Submodule

variable {B E : Type} [Fintype B] [Fintype E]
local notation "F" => (B ⊕ E)
local notation "liftB" => (nativeBasicLift0203 (K:=ℂ) (B:=B) (E:=E))

/-- Choose actual frames of the three retained coefficient spaces, with
the WC label count fixed by the original W and W′ dimensions rather than
by a new complement or a witness-dependent index type. -/
theorem x2_actual_retained_marked_frames1818
    (W WP WC : Submodule ℂ (F → ℂ))
    (hBasic : ∀ x ∈ W, ∀ j : E,x (.inr j)=0)
    (hSup : WP ⊔ WC = W) (hDis : Disjoint WP WC) :
    let A := Fin (finrank ℂ W)
    let D := Fin (finrank ℂ WP)
    let C := Fin (finrank ℂ W - finrank ℂ WP)
    ∃ (w : A → B → ℂ) (wp : D → B → ℂ) (wc : C → B → ℂ),
      LinearIndependent ℂ (fun i => liftB (w i)) ∧
      LinearIndependent ℂ (fun i => liftB (wp i)) ∧
      (Submodule.span ℂ (Set.range w)).map liftB = W ∧
      Submodule.span ℂ (Set.range (fun i => liftB (wp i))) = WP ∧
      Submodule.span ℂ (Set.range (fun i => liftB (wc i))) = WC ∧
      (∀ j,wp j ∈ Submodule.span ℂ (Set.range w)) ∧
      (∀ j,wc j ∈ Submodule.span ℂ (Set.range w)) := by
  intro A D C
  have hp : WP ≤ W := hSup ▸ (show WP ≤ WP ⊔ WC from le_sup_left)
  have hc : WC ≤ W := hSup ▸ (show WC ≤ WP ⊔ WC from le_sup_right)
  have hn : finrank ℂ WC = finrank ℂ W - finrank ℂ WP := by
    have hh := Submodule.finrank_sup_add_finrank_inf_eq WP WC
    rw [hSup,disjoint_iff.mp hDis,finrank_bot,add_zero] at hh
    omega
  obtain ⟨w,hw,hWS⟩ := x2_retained_basic_basis1818 W hBasic
  obtain ⟨wp,hwp,hPS⟩ := x2_retained_basic_basis1818 WP (fun x hx => hBasic x (hp hx))
  have hx (n : ℕ) (he : n = finrank ℂ WC) : ∃ wc : Fin n → B → ℂ,
      Submodule.span ℂ (Set.range (fun (i : Fin n) => liftB (wc i))) = WC := by
    subst n
    obtain ⟨wc,_,hCS⟩ := x2_retained_basic_basis1818 WC (fun x hx => hBasic x (hc hx))
    exact ⟨wc,hCS⟩
  obtain ⟨wc,hCS⟩ := hx _ hn.symm
  have hMap : (Submodule.span ℂ (Set.range w)).map liftB = W := by
    rw [Submodule.map_span,← Set.range_comp]
    exact hWS
  have hReflect (x : B → ℂ) (hx : liftB x ∈ W) :
      x ∈ Submodule.span ℂ (Set.range w) := by
    rw [← hMap] at hx
    obtain ⟨v,hv,he⟩ := hx
    have hvx : v = x := funext fun i => congrFun he (.inl i)
    exact hvx ▸ hv
  refine ⟨w,wp,wc,hw,hwp,hMap,hPS,hCS,fun j => hReflect _ (hp ?_),
    fun j => hReflect _ (hc ?_)⟩
  · rw [← hPS]
    exact Submodule.subset_span ⟨j,rfl⟩
  · rw [← hCS]
    exact Submodule.subset_span ⟨j,rfl⟩

#print axioms x2_actual_retained_marked_frames1818
end RectangularH3.X2
