import ThirdG9LiteralPairSide0945

namespace RectangularH3.ThirdG9
open Matrix

noncomputable section

/-- Isolate the literal Q crossing test on the unchanged two-slice mask.
A surviving P factor must be its original owner arm, not an unrelated vanishing form. -/
theorem g9_pair_isolate_Q_test1207 {a b c r : ℕ} {S U : Type*} [Fintype U]
    (sel : U → G9Col0412 a b c r S)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (group : Fin r → Fin c) (extra : Fin r → Fin c → ℂ)
    (l k : S → Fin r) (rev : S → Bool)
    (i : Fin r) (P Q : Fin c) (hne : P ≠ Q) (v : Fin a → ℂ) (z : Fin b → ℂ)
    (w : G9PairRow0945 a b c P Q → ℂ)
    (h : (g9PairAugment0857 {P,Q} sel x y group extra l k rev i P Q v z)ᵀ.mulVec w = 0)
    (hFirst : ∀ o t, group o ∈ ({P,Q} : Finset (Fin c)) → ∃ q, sel q = .inl (o,.inl t))
    (hSecond : ∀ o t, group o ∈ ({P,Q} : Finset (Fin c)) → ∃ q, sel q = .inl (o,.inr (.inl t)))
    (q : U ⊕ Bool) :
    let f := g9PhysicalFactors0945 x y group extra l k rev i P Q v z (Sum.map sel id q)
    f.2.2 Q ≠ 0 →
    (f.2.2 P = 0 ∨ ∃ o, group o = P ∧ (x o = f.1 ∨ y o = f.2.1)) →
    g9PairSliceEval0945 w Q (by simp) f.1 f.2.1 = 0 := by
  intro f hq hp
  have hh := g9_pair_literal_column_dual0945 sel x y group extra l k rev i P Q hne v z w h q
  change f.2.2 P * g9PairSliceEval0945 w P (by simp) f.1 f.2.1 +
    f.2.2 Q * g9PairSliceEval0945 w Q (by simp) f.1 f.2.1 = 0 at hh
  have hz : f.2.2 P * g9PairSliceEval0945 w P (by simp) f.1 f.2.1 = 0 := by
    rcases hp with h0|⟨o,ho,hx|hy⟩
    · simp [h0]
    · have hm : group o ∈ ({P,Q} : Finset (Fin c)) := by simp [ho]
      have hO := g9_pair_owner_slice_zero0945 sel x y group extra l k rev i P Q hne v z w h
        o hm (fun t => hFirst o t hm) (fun t => hSecond o t hm)
      have h1 : g9PairSliceEval0945 w P (by simp) f.1 f.2.1 = 0 := by
        simpa [ho,hx] using hO.2 f.2.1
      rw [h1,mul_zero]
    · have hm : group o ∈ ({P,Q} : Finset (Fin c)) := by simp [ho]
      have hO := g9_pair_owner_slice_zero0945 sel x y group extra l k rev i P Q hne v z w h
        o hm (fun t => hFirst o t hm) (fun t => hSecond o t hm)
      have h1 : g9PairSliceEval0945 w P (by simp) f.1 f.2.1 = 0 := by
        simpa [ho,hy] using hO.1 f.1
      rw [h1,mul_zero]
  rw [hz,zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left hq

#print axioms g9_pair_isolate_Q_test1207
end
end RectangularH3.ThirdG9
