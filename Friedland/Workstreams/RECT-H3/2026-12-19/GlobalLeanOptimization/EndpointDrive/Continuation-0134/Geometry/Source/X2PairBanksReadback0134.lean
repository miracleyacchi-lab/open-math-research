import X2TwoSlopePairs0134
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RectangularH3.X2

open LinearMap
variable {k A B C : Type*} [Field k] [Fintype A] [Fintype B]

/-- An explicit W′ using the pair coordinates; singles and unused
original labels remain zero. -/
def rawPairSubframe0134 :
    (A → k) →ₗ[k] (PairLabels0134 A B C → k) :=
  pairedFrame0134 (fun _ => 1) ∘ₗ
    (LinearMap.id : (A→k) →ₗ[k] (A→k)).prod (0 : (A→k) →ₗ[k] (B→k))

omit [Fintype A] [Fintype B] in
private theorem paired_frame_injective_0134 (d : PairLabels0134 A B C → k)
    (hn : ∀ l, d l ≠ 0) : Function.Injective (pairedFrame0134 d) := by
  intro a b h
  apply Prod.ext
  · funext i
    have h' := congrFun h (.inl (.inl i))
    change d (.inl (.inl i)) * a.1 i = d (.inl (.inl i)) * b.1 i at h'
    exact mul_left_cancel₀ (hn _) h'
  · funext i
    have h' := congrFun h (.inr (.inl i))
    change d (.inr (.inl i)) * a.2 i = d (.inr (.inl i)) * b.2 i at h'
    exact mul_left_cancel₀ (hn _) h'

theorem actual_pair_banks_0134
    (s : PairLabels0134 A B C → k) (s₀ star : k)
    (hs : Function.Injective s) (h₀ : ∀ l, s l ≠ s₀) (hstar : ∀ l, s l ≠ star)
    (ha : s₀ ≠ star) :
    let W : Submodule k (PairLabels0134 A B C → k) := LinearMap.range (pairedFrame0134 (fun _ => 1))
    let W' : Submodule k (PairLabels0134 A B C → k) := LinearMap.range rawPairSubframe0134
    let D₀ := coordinateDiagonal (slopeDiagonal0113 s s₀)
    let Dstar := coordinateDiagonal (slopeDiagonal0113 s star)
    W' ≤ W ∧ Module.finrank k W = Fintype.card A + Fintype.card B ∧
      Module.finrank k (W.map D₀) = Fintype.card A + Fintype.card B ∧
      Module.finrank k (W.map Dstar) = Fintype.card A + Fintype.card B ∧
      Module.finrank k (W'.map Dstar) = Fintype.card A ∧
      Disjoint W (W'.map Dstar) ∧ Disjoint (W.map D₀) (W'.map Dstar) := by
  dsimp only
  have hcomp (d : PairLabels0134 A B C → k) :
      (coordinateDiagonal d).comp (pairedFrame0134 (fun _ => 1)) = pairedFrame0134 d := by
    apply LinearMap.ext
    intro x
    funext l
    rcases l with (l|l)
    · cases l <;> simp [coordinateDiagonal,pairedFrame0134]
    · cases l <;> simp [coordinateDiagonal,pairedFrame0134]
  have hsub : LinearMap.range (rawPairSubframe0134 (A:=A) (B:=B) (C:=C) (k:=k)) ≤
      LinearMap.range (pairedFrame0134 (fun _ => 1)) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨(x,0),rfl⟩
  have hst : (coordinateDiagonal (slopeDiagonal0113 s star)).comp rawPairSubframe0134 =
      starFrame0134 s star := by
    apply LinearMap.ext
    intro x
    change ((coordinateDiagonal (slopeDiagonal0113 s star)).comp
      (pairedFrame0134 (fun _ => 1))) (x,0) = starFrame0134 s star x
    rw [hcomp]
    rfl
  have hstarI : Function.Injective (starFrame0134 s star) := by
    intro x y h
    have hp := paired_frame_injective_0134 (slopeDiagonal0113 s star)
      (fun l => inv_ne_zero (sub_ne_zero.mpr (hstar l))) h
    exact congrArg Prod.fst hp
  have hdim (d : PairLabels0134 A B C → k) (hd : ∀ l,d l ≠ 0) :
      Module.finrank k (LinearMap.range (pairedFrame0134 d)) =
        Fintype.card A + Fintype.card B := by
    rw [LinearMap.finrank_range_of_inj (paired_frame_injective_0134 d hd),
      Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card]
  rw [← LinearMap.range_comp, ← LinearMap.range_comp, ← LinearMap.range_comp,
    hcomp,hcomp,hst]
  exact ⟨hsub, hdim _ (fun _ => one_ne_zero),
    hdim _ (fun l => inv_ne_zero (sub_ne_zero.mpr (h₀ l))),
    hdim _ (fun l => inv_ne_zero (sub_ne_zero.mpr (hstar l))),
    (LinearMap.finrank_range_of_inj hstarI).trans (Module.finrank_fintype_fun_eq_card k),
    (two_slope_pairs_transverse_0134 s s₀ star hs h₀ hstar ha).1,
    (two_slope_pairs_transverse_0134 s s₀ star hs h₀ hstar ha).2⟩

#print axioms actual_pair_banks_0134
end RectangularH3.X2
