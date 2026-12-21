import X2NativeRadoConsume0245

namespace RectangularH3.X2
open RectangularH3.X1 Module
variable {K G I J : Type*} [Field K] [Fintype G] [DecidableEq G]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [Fintype I] [Fintype J] [DecidableEq (rawBasic0134 (B:=B))]

/-- The underfull branch of X.2: keep every original eligible basic label.
The conclusion is independence modulo the same H₀, not saturation.
Original nonbasic slot maps must still supply the residual directions. -/
theorem literal_hall_rado_underfull0331 (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (p : G → ℕ) (f : (G→ℕ)→ℤ) (roster : Finset (rawBasic0134 (B:=B)))
    (hCard : roster.card ≤ finrank K ((I×J→K) ⧸ Submodule.span K (Set.range (A.core i j))))
    (hCap : ∀ u, ownerCounts0113 Sigma.fst roster u ≤ p u)
    (hProfile : ∀ s, s ⊆ roster → (literalAugProfile0245 A i j s : ℤ) =
      f (ownerCounts0113 Sigma.fst s))
    (hEnv : ∀ t, (∀ u,t u≤p u) →
      min (finrank K ((I×J→K) ⧸ Submodule.span K (Set.range (A.core i j))) : ℤ)
        (∑ u : G,(t u : ℤ)) ≤ f t) :
    let H0 := Submodule.span K (Set.range (A.core i j))
    ∃ z : roster → J → K,
      LinearIndependent K (H0.mkQ ∘ fun l : roster => freeThirdColumn0134 (A.freeBasicY l) (z l)) ∧
      (roster.card = finrank K ((I×J→K) ⧸ H0) →
        H0 ⊔ Submodule.span K (Set.range
          (fun l : roster => freeThirdColumn0134 (A.freeBasicY l) (z l))) = ⊤) := by
  apply x2_original_free_third_values0134 (Submodule.span K (Set.range (A.core i j)))
    (fun l => freeThirdColumn0134 (A.freeBasicY l)) Sigma.fst p f roster hCard hCap _ hEnv
  intro s hs
  rw [← literal_profile_quotient_read0245]
  exact hProfile s hs

#print axioms literal_hall_rado_underfull0331
end RectangularH3.X2
