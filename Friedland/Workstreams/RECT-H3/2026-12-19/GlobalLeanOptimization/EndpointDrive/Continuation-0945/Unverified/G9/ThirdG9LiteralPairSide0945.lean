import ThirdG9LiteralPairDual0945

namespace RectangularH3.ThirdG9
open Matrix
open scoped BigOperators

noncomputable section

/-- At a pair conormal, all literal owner arms vanish. Hence the product
test on that same physical slice vanishes against its owner direction
with ANY opposite vector, without choosing a canonical owner frame. -/
theorem g9_pair_owner_slice_zero0945 {a b c r : ℕ} {S U : Type*} [Fintype U]
    (sel : U → G9Col0412 a b c r S)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (group : Fin r → Fin c) (extra : Fin r → Fin c → ℂ)
    (l k : S → Fin r) (rev : S → Bool)
    (i : Fin r) (P Q : Fin c) (hne : P ≠ Q) (v : Fin a → ℂ) (z : Fin b → ℂ)
    (w : G9PairRow0945 a b c P Q → ℂ)
    (h : (g9PairAugment0857 {P,Q} sel x y group extra l k rev i P Q v z)ᵀ.mulVec w = 0)
    (o : Fin r) (ho : group o ∈ ({P,Q} : Finset (Fin c)))
    (hFirst : ∀ j, ∃ q, sel q = .inl (o,.inl j))
    (hSecond : ∀ j, ∃ q, sel q = .inl (o,.inr (.inl j))) :
    (∀ f, g9PairSliceEval0945 w (group o) ho f (y o) = 0) ∧
    (∀ g, g9PairSliceEval0945 w (group o) ho (x o) g = 0) := by
  classical
  have hp (f) (g)
      (he : ∃ q : U ⊕ Bool,
        g9PhysicalFactors0945 x y group extra l k rev i P Q v z (Sum.map sel id q) =
          (f,g,Pi.single (group o) 1)) :
      g9PairSliceEval0945 w (group o) ho f g = 0 := by
    obtain ⟨q,hq⟩ := he
    have hw := g9_pair_literal_column_dual0945 sel x y group extra l k rev i P Q hne v z w h q
    dsimp only at hw
    rw [hq] at hw
    have hmem : group o = P ∨ group o = Q := by simpa using ho
    rcases hmem with hP|hQ
    · simpa [hP,Pi.single_apply,hne.symm] using hw
    · simpa [hQ,Pi.single_apply,hne] using hw
  have hleft (j : Fin a) :
      g9PairSliceEval0945 w (group o) ho (Pi.single j 1) (y o) = 0 := by
    obtain ⟨q,hq⟩ := hFirst j
    exact hp _ _ ⟨.inl q,by simp [hq,g9PhysicalFactors0945]⟩
  have hright (j : Fin b) :
      g9PairSliceEval0945 w (group o) ho (x o) (Pi.single j 1) = 0 := by
    obtain ⟨q,hq⟩ := hSecond j
    exact hp _ _ ⟨.inl q,by simp [hq,g9PhysicalFactors0945]⟩
  constructor
  · intro f
    have hh (j : Fin a) : (∑ t : Fin b, y o t * w ⟨(j,t,group o),ho⟩) = 0 := by
      simpa [g9PairSliceEval0945,Pi.single_apply,ite_mul,Finset.sum_ite_eq'] using hleft j
    unfold g9PairSliceEval0945
    simp only [mul_assoc,← Finset.mul_sum,hh,mul_zero,Finset.sum_const_zero]
  · intro g
    have hh (j : Fin b) : (∑ t : Fin a, x o t * w ⟨(t,j,group o),ho⟩) = 0 := by
      simpa [g9PairSliceEval0945,Pi.single_apply,mul_ite,ite_mul,Finset.sum_ite_eq'] using hright j
    unfold g9PairSliceEval0945
    rw [Finset.sum_comm]
    simp only [mul_right_comm (x o _) (g _) (w _),← Finset.sum_mul,hh,zero_mul,Finset.sum_const_zero]

#print axioms g9_pair_owner_slice_zero0945
end
end RectangularH3.ThirdG9
