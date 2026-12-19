import CoreFanWeightedPrefixGuards436
import CoreFanWeightedPrefixCapacity437

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
open scoped Matrix BigOperators
noncomputable section
variable {a b c k : ℕ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
local notation "rr" => expected a b c
local notation "A" => Arm293 a b c rr
local notation "V" => (Fin a × Fin b → ℂ)

theorem fan_weighted_actual_prefix438 (s : Strict a b c)
    (hE : L a b≤deficit a b c) (e : I ⊕ J ≃ Fiber293 a b c)
    (hD : fanRawPolyDen307 (r:=rr) e≠0)
    (U : Finset (Fin rr)) (ha : U.card≤a) (hk : U.card≤k)
    (hcap : a+U.card≤rr) (hk0 : 0<k) (hkb : k≤b)
    (good : (A ⊕ J → ℂ) → Prop) (hg : Generic good)
    (hwidth : ∀ u, good u → ∀ i,
      let R := rawRadialSpan313 (u ∘ Sum.inl)
      let C := extendedContact308 Sum.inl (fanRawWord307 e) u
      let T := rawPairTangent313 (u ∘ Sum.inl) i
      L a b - finrank ℂ (range ((C.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) ≤ b-k) :
    Generic (fun z : A ⊕ J → ℂ =>
      let f := fanRawWord307 (r:=rr) e
      let R := rawRadialSpan313 (z ∘ Sum.inl)
      let J₀ (i : ↥U) := range ((fanWeightedLocalImage430 (z ∘ Sum.inl) i.val).domRestrict
        (ker ((extendedBorder308 Sum.inl f i.val).map (eval z)).mulVecLin))
      good z ∧ eval z (fanRawPolyDen307 e)≠0 ∧
      ((literalJac293 (literalMarkOf294 (z ∘ Sum.inl)))*ᵥ(fun p => eval z (f p))=0 →
      ∀ G : Module.Dual ℂ V, G≠0 →
        G∈(extendedContact308 Sum.inl f z).dualAnnihilator →
        (∀ i : ↥U, G∈(range ((extendedPair308 (c:=c) Sum.inl i.val).map (eval z)).mulVecLin).dualAnnihilator) →
        (∑ i, finrank ℂ (J₀ i)) ≤
          finrank ℂ ↥((filteredContactSpace461 (fun p => C (eval z (f p))) (z ∘ Sum.inl) U).map R.mkQ))) := by
  classical
  obtain ⟨outside⟩ := fan_weighted_prefix_capacity437 (a:=a) U hcap
  obtain ⟨d,P,hP⟩ := fan_low_actual_core_fans319 s hE k hk0 hkb e hD good hg hwidth
  let μ : A ↪ A ⊕ J := Function.Embedding.inl
  have hp' := hP.mono (fun z hz i v => (hz.2 i).2 v)
  have hkr := hkb.trans (fan_expected_ge_second_axis307 s)
  have hguards := fan_weighted_prefix_guards436 μ U ha (ha.trans s.ordered₁) hk hkr d P hp'
  have hRank := fan_weighted_prefix_rank435 e U hD s.ordered₁ outside
    (N := fun i => Fin (d i.val) → ℂ)
  apply ((hP.and hguards).and hRank).mono
  intro z hz
  dsimp only at hz ⊢
  refine ⟨hz.1.1.1.1,hz.1.1.1.2,?_⟩
  intro hf G hG hZ hZi
  obtain ⟨hx,hy,⟨p,hp⟩,⟨q,hq⟩,hInd⟩ := hz.1.2
  exact hz.2 hf G hG hZ hZi hx hy p q hp hq
    (fun i => ((P i.val).map (eval z)).mulVecLin) (fun i => (hz.1.1.2 i.val).1) hInd

#print axioms fan_weighted_actual_prefix438
end
end RectangularH3.FortyEight.SmallWide
