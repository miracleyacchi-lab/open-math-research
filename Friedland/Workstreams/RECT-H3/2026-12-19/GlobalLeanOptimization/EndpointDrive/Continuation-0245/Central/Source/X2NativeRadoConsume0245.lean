import X2NormalizedFullFreeAction0203
import X2SameH0Representatives0134

namespace RectangularH3.X2
open RectangularH3.X1 Module
variable {K G I J : Type*} [Field K] [Fintype G] [DecidableEq G]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [Fintype I] [Fintype J] [DecidableEq (rawBasic0134 (B:=B))]

noncomputable def literalAugProfile0245 (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (s : Finset (rawBasic0134 (B:=B))) :=
  (augmentedFreeThird0134 (A.core i j) A.freeBasicY s).rank -
    (augmentedFreeThird0134 (A.core i j) A.freeBasicY ∅).rank

omit [Fintype G] [DecidableEq G] in
theorem literal_profile_quotient_read0245 (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (s : Finset (rawBasic0134 (B:=B))) :
    let H0 := Submodule.span K (Set.range (A.core i j))
    literalAugProfile0245 A i j s =
      finrank K ↑(s.sup (fun l => ((freeThirdColumn0134 (J:=J) (A.freeBasicY l)).range).map H0.mkQ)) := by
  unfold literalAugProfile0245
  rw [augmented_freeThird_rank_readback0134, augmented_freeThird_rank_readback0134]
  let H0 := Submodule.span K (Set.range (A.core i j))
  let V (t : Finset (rawBasic0134 (B:=B))) : Submodule K ((I×J→K) ⧸ H0) :=
    t.sup (fun l => ((freeThirdColumn0134 (J:=J) (A.freeBasicY l)).range).map H0.mkQ)
  change finrank K H0 + finrank K ↑(V s) -
      (finrank K H0 + finrank K ↑(V ∅)) = finrank K ↑(V s)
  have hz : V ∅ = ⊥ := rfl
  rw [hz,finrank_bot,add_zero,Nat.add_sub_cancel_left]

/-- Consume the original Rado rather than an abstract list of representative
vectors. The profile is exactly the rank difference of the two complete
matrices on the very same H0, not the rank of a fixed-z submatrix. -/
theorem literal_hall_rado0245 (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (cap : G → ℕ) (f : (G→ℕ)→ℤ) (roster : Finset (rawBasic0134 (B:=B)))
    (hEnough : finrank K ((I×J→K) ⧸ Submodule.span K (Set.range (A.core i j))) ≤ roster.card)
    (hCap : ∀ u, ownerCounts0113 Sigma.fst roster u ≤ cap u)
    (hProfile : ∀ s, s ⊆ roster → (literalAugProfile0245 A i j s : ℤ) =
      f (ownerCounts0113 Sigma.fst s))
    (hEnv : ∀ t, (∀ u,t u≤cap u) →
      min (finrank K ((I×J→K) ⧸ Submodule.span K (Set.range (A.core i j))) : ℤ)
        (∑ u : G,(t u : ℤ)) ≤ f t) :
    let H0 := Submodule.span K (Set.range (A.core i j))
    ∃ s : Finset (rawBasic0134 (B:=B)), s ⊆ roster ∧
      s.card=finrank K ((I×J→K) ⧸ H0) ∧ ∃ z : s→J→K,
      LinearIndependent K (H0.mkQ ∘ fun l : s => freeThirdColumn0134 (A.freeBasicY l) (z l)) ∧
      H0 ⊔ Submodule.span K (Set.range
        (fun l : s => freeThirdColumn0134 (A.freeBasicY l) (z l))) = ⊤ := by
  apply x2_saturating_original_subset0134 (Submodule.span K (Set.range (A.core i j)))
    (fun l => freeThirdColumn0134 (A.freeBasicY l)) Sigma.fst cap f roster hEnough hCap _ hEnv
  intro s hs
  rw [← literal_profile_quotient_read0245 A i j s]
  exact hProfile s hs

#print axioms literal_profile_quotient_read0245
#print axioms literal_hall_rado0245
end RectangularH3.X2
