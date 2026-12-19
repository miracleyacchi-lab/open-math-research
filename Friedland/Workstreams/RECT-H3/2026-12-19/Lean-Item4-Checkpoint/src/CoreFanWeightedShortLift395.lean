import CoreFanWeightedOutsideVanish394
import CoreFanGenericRadial313

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
open scoped Matrix BigOperators
noncomputable section
variable {a b c r : ℕ} {I J T : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype T] [DecidableEq T]
local notation "A" => Arm293 a b c r
local notation "V" => (Fin a × Fin b → ℂ)

theorem fan_weighted_short_relation_lift395 (e : I ⊕ J ≃ Fiber293 a b c)
    (t : T ↪ Fin r) (hD : fanRawPolyDen307 (r:=r) e≠0)
    (hab : a≤b) (outside : Fin a ↪ {i : Fin r // i ∉ Set.range t}) :
    Generic (fun x : A ⊕ J → ℂ =>
      ∀ (G : Module.Dual ℂ V), G≠0 →
        G ∈ (extendedContact308 Sum.inl (fanRawWord307 e) x).dualAnnihilator →
        (∀ i, G∈(range ((extendedPair308 (c:=c) Sum.inl (t i)).map (eval x)).mulVecLin).dualAnnihilator) →
        ∀ W : T → Col302 a b c → ℂ,
          (∀ i, ((extendedBorder308 Sum.inl (fanRawWord307 e) (t i)).map (eval x))*ᵥ W i=0) →
          let S := ∑ i, ((contactImagePoly300 (c:=c) (t i)).map (eval (x ∘ Sum.inl)))*ᵥ W i
          S ∈ rawRadialSpan313 (x ∘ Sum.inl) →
            ∃ l : T → ℂ, S=∑ i, l i • literalRadial302 (x ∘ Sum.inl) (t i)) := by
  classical
  apply (fan_weighted_outside_vanish394 e t hD hab outside).mono
  intro x hx G hG hZ hZi W hW
  let S := ∑ i, ((contactImagePoly300 (c:=c) (t i)).map (eval (x ∘ Sum.inl)))*ᵥ W i
  dsimp only
  intro hS
  change S ∈ Submodule.span ℂ (Set.range (literalRadial302 (x ∘ Sum.inl))) at hS
  obtain ⟨l,hl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hS
  let u : FanRelCols372 T a b c r → ℂ := Sum.elim (fun ij => W ij.1 ij.2) (fun j => -l j)
  have hu : ((fanWeightedActualRel372 Sum.inl (fanRawWord307 e) t).map (eval x))*ᵥ u=0 := by
    apply (fan_weighted_relation_kernel376 Sum.inl (fanRawWord307 e) t x u).mpr
    refine ⟨hW,?_⟩
    change S+ ∑ j, (-l j) • literalRadial302 (x ∘ Sum.inl) j=0
    rw [hl.symm]
    simp only [neg_smul,Finset.sum_neg_distrib,add_neg_cancel]
  refine ⟨l ∘ t,?_⟩
  change S=_
  rw [← hl]
  have hzero (j : Fin r) (hj : j∉Set.range t) : l j=0 := by
    have hz := hx G hG hZ hZi u hu j hj
    exact neg_eq_zero.mp hz
  symm
  let F (j : Fin r) : V := l j • literalRadial302 (x ∘ Sum.inl) j
  change (∑ i : T, F (t i)) = ∑ j : Fin r, F j
  calc
    _ = ∑ j ∈ Finset.univ.map t, F j := (Finset.sum_map Finset.univ t F).symm
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (by
      intro j _ hj
      have hnr : j∉Set.range t := fun ⟨k,hk⟩ => hj (Finset.mem_map.mpr ⟨k,Finset.mem_univ _,hk⟩)
      simp [F,hzero j hnr])

#print axioms fan_weighted_short_relation_lift395
end
end RectangularH3.FortyEight.SmallWide
