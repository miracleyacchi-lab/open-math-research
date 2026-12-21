import X2H0LiteralBanks0134
import Mathlib.Tactic.Ring

namespace RectangularH3.X2
variable {K B E I J : Type*} [Field K] [Fintype B]

def primaryCoefficientColumn0245 (D : LiteralDonor0134 K B E I J) (h : B⊕E) :
    (B→K) →ₗ[K] (I×J→K) where
  toFun w := primaryDifference0134 D h w
  map_add' f g := by
    funext r
    simp [primaryDifference0134,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a f := by
    funext r
    simp only [primaryDifference0134,Pi.smul_apply,smul_eq_mul,← mul_assoc,← Finset.mul_sum]
    
def secondaryCoefficientColumn0245 (D : LiteralDonor0134 K B E I J) (s : K) (h : E) :
    (B→K) →ₗ[K] (I×J→K) where
  toFun w := secondaryDifference0134 D s h w
  map_add' f g := by
    funext r
    simp [secondaryDifference0134,Pi.add_apply,add_mul,Finset.sum_add_distrib,neg_add]
  map_smul' a f := by
    funext r
    simp only [secondaryDifference0134,Pi.smul_apply,smul_eq_mul,← mul_assoc,← Finset.mul_sum]
    ring

private theorem image_frame_le0245 {U V A A' : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (L : U→ₗ[K] V) (f : A→U) (f' : A'→U)
    (h : Submodule.span K (Set.range f) ≤ Submodule.span K (Set.range f'))
    (H : Submodule K V) (hH : ∀ a', L (f' a') ∈ H) (a : A) :
    L (f a) ∈ H := by
  apply (Submodule.map_le_iff_le_comap.mp
    (show (Submodule.span K (Set.range f')).map L ≤ H by
      rw [Submodule.map_span]
      exact Submodule.span_le.mpr (by rintro _ ⟨_,⟨b,rfl⟩,rfl⟩; exact hH b)))
  exact h (Submodule.subset_span ⟨a,rfl⟩)

variable {C Q T Q' T' W W' WP WP' V V' WC WC' : Type*} [Fintype C]

/-- Literal H0 is independent of which bases represent the actual four
coefficient spaces. In particular, canonical cofactor bases may be used
after changing original basic labels without changing the primitive H0. -/
theorem literal_core_frames_span0245
    (D : LiteralDonor0134 K B (Q⊕T) I J)
    (F : LiteralDonor0134 K C (Q'⊕T') I J) (s : K)
    (w : W→B→K) (w' : W'→B→K) (wp : WP→B→K) (wp' : WP'→B→K)
    (v : V→C→K) (v' : V'→C→K) (vc : WC→C→K) (vc' : WC'→C→K)
    (hw : Submodule.span K (Set.range w)=Submodule.span K (Set.range w'))
    (hp : Submodule.span K (Set.range wp)=Submodule.span K (Set.range wp'))
    (hv : Submodule.span K (Set.range v)=Submodule.span K (Set.range v'))
    (hc : Submodule.span K (Set.range vc)=Submodule.span K (Set.range vc')) :
    Submodule.span K (Set.range (literalCoreColumn0134 D F w wp s v vc)) =
    Submodule.span K (Set.range (literalCoreColumn0134 D F w' wp' s v' vc')) := by
  have sub {A A' U U' Z Z' L L' : Type*}
      (a : A→B→K) (a' : A'→B→K) (u : U→B→K) (u' : U'→B→K)
      (z : Z→C→K) (z' : Z'→C→K) (l : L→C→K) (l' : L'→C→K)
      (ha : Submodule.span K (Set.range a) ≤ Submodule.span K (Set.range a'))
      (hu : Submodule.span K (Set.range u) ≤ Submodule.span K (Set.range u'))
      (hz : Submodule.span K (Set.range z) ≤ Submodule.span K (Set.range z'))
      (hl : Submodule.span K (Set.range l) ≤ Submodule.span K (Set.range l')) :
      Submodule.span K (Set.range (literalCoreColumn0134 D F a u s z l)) ≤
        Submodule.span K (Set.range (literalCoreColumn0134 D F a' u' s z' l')) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    cases m with
    | inl m =>
      cases m with
      | basicOrd b => exact Submodule.subset_span ⟨.inl (.basicOrd b),rfl⟩
      | specialOrd t => exact Submodule.subset_span ⟨.inl (.specialOrd t),rfl⟩
      | basicDiff b k =>
        exact image_frame_le0245 (primaryCoefficientColumn0245 D (.inl b)) a a' ha _
          (fun x => Submodule.subset_span ⟨.inl (.basicDiff b x),rfl⟩) k
      | specialDiff t k =>
        exact image_frame_le0245 (primaryCoefficientColumn0245 D (.inr (.inr t))) u u' hu _
          (fun x => Submodule.subset_span ⟨.inl (.specialDiff t x),rfl⟩) k
    | inr m =>
      cases m with
      | routineOrd q => exact Submodule.subset_span ⟨.inr (.routineOrd q),rfl⟩
      | specialOrd t => exact Submodule.subset_span ⟨.inr (.specialOrd t),rfl⟩
      | routineDiff q k =>
        exact image_frame_le0245 (secondaryCoefficientColumn0245 F s (.inl q)) z z' hz _
          (fun x => Submodule.subset_span ⟨.inr (.routineDiff q x),rfl⟩) k
      | specialDiff t k =>
        exact image_frame_le0245 (secondaryCoefficientColumn0245 F (F.slope (.inr (.inr t))) (.inr t)) l l' hl _
          (fun x => Submodule.subset_span ⟨.inr (.specialDiff t x),rfl⟩) k
  exact le_antisymm
    (sub w w' wp wp' v v' vc vc' hw.le hp.le hv.le hc.le)
    (sub w' w wp' wp v' v vc' vc hw.ge hp.ge hv.ge hc.ge)

#print axioms literal_core_frames_span0245
end RectangularH3.X2
