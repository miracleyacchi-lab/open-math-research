import ThirdG9LiteralQIsolate1207
import ThirdG9LiteralPairIsolated0945

namespace RectangularH3.ThirdG9
open Matrix
noncomputable section

/-- At the common collapse, one and the same literal edge supplies both
crossing tests. Each crossing has mask on both receiver axes; the other
side is killed by its actual owner, not by an assumed zero mask. The
remaining augmented velocity columns already have literal singleton masks. -/
theorem g9_odd_bridge_literal_tests1300 {a b c r : ℕ} {S U : Type*} [Fintype U]
    (sel : U → G9Col0412 a b c r S)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (group : Fin r → Fin c) (extra : Fin r → Fin c → ℂ)
    (l k : S → Fin r) (rev : S → Bool)
    (i j α β : Fin r) (P Q : Fin c) (hne : P ≠ Q) (v : Fin a → ℂ) (z : Fin b → ℂ)
    (hx : x i = x α) (hy : y i = y β)
    (hα : group α = P) (hβ : group β = Q)
    (hmP : extra i P ≠ 0) (hmQ : extra i Q ≠ 0)
    (ea eb : S) (e0 : U) (e1 : U)
    (he0 : sel e0 = .inr ea) (he1 : sel e1 = .inr eb)
    (hl0 : l ea=i) (hl1 : l eb=i) (hk0 : k ea=j) (hk1 : k eb=j)
    (hrev0 : rev ea=true) (hrev1 : rev eb=false)
    (w : G9PairRow0945 a b c P Q → ℂ)
    (h : (g9PairAugment0857 {P,Q} sel x y group extra l k rev i P Q v z)ᵀ.mulVec w = 0)
    (hFirst : ∀ o t, group o ∈ ({P,Q} : Finset (Fin c)) → ∃ q, sel q = .inl (o,.inl t))
    (hSecond : ∀ o t, group o ∈ ({P,Q} : Finset (Fin c)) →
      ∃ q, sel q = .inl (o,.inr (.inl t))) :
    let F := g9PairSliceEval0945 w P (by simp)
    let G := g9PairSliceEval0945 w Q (by simp)
    F (x j) (y β) = 0 ∧ G (x α) (y j) = 0 ∧
      F v (y β) = 0 ∧ G (x α) z = 0 := by
  classical
  dsimp only
  have hP' := g9_pair_isolate_P_test0945 sel x y group extra l k rev i P Q hne v z w h
    hFirst hSecond (.inl e0)
  have hQ' := g9_pair_isolate_Q_test1207 sel x y group extra l k rev i P Q hne v z w h
    hFirst hSecond (.inl e1)
  have hPV := g9_pair_isolate_P_test0945 sel x y group extra l k rev i P Q hne v z w h
    hFirst hSecond (.inr false)
  have hQV := g9_pair_isolate_Q_test1207 sel x y group extra l k rev i P Q hne v z w h
    hFirst hSecond (.inr true)
  dsimp only at hP' hQ' hPV hQV
  simp only [Sum.map_inl,he0,hrev0,g9PhysicalFactors0945,if_true,hl0,hk0,hy] at hP'
  simp only [Sum.map_inl,he1,hrev1,g9PhysicalFactors0945,Bool.false_eq_true,if_false,hl1,hk1,hx] at hQ'
  refine ⟨hP' hmP (Or.inr ⟨β,hβ,Or.inr rfl⟩),
    hQ' hmQ (Or.inr ⟨α,hα,Or.inl rfl⟩),?_,?_⟩
  · simpa only [Sum.map_inr,id_eq,g9PhysicalFactors0945,hy] using
      hPV (by simp [g9PhysicalFactors0945]) (Or.inl (by simp [g9PhysicalFactors0945,hne.symm]))
  · simpa only [Sum.map_inr,id_eq,g9PhysicalFactors0945,hx] using
      hQV (by simp [g9PhysicalFactors0945]) (Or.inl (by simp [g9PhysicalFactors0945,hne]))

end
end RectangularH3.ThirdG9
