import ResearchVerification.Friedland.SquareH2.StructuredMinrankCover

/-! Connect the exact natural chart counts to the previously
proved integer Schur-cost inequality. All truncated subtractions
are justified by the actual feasible ranks. This is the closed
structured minrank gate used by the large odd-axis schedules. -/

namespace ResearchVerification.Friedland.SquareH2.StructuredClosedBudget

open Matrix MvPolynomial
open scoped BigOperators Classical

theorem cast_cost (k u G c x y z : ℕ)
    (hG : 1 ≤ G) (hc : c ≤ k)
    (hx : x ≤ k-c) (hxu : x ≤ u)
    (hy : y ≤ k-c) (hyu : y ≤ u)
    (hzx : z ≤ u-x) (hzy : z ≤ u-y) :
    (StructuredMinrankCover.cost k u G c x y z : ℤ)=
      PairIncidenceArithmetic.schurCost k u G c x y z := by
  have h1 : 1 ≤ 2*G := by omega
  have h2 : x ≤ k-c+u := le_trans hx (by omega)
  have h3 : y ≤ k-c+u := by omega
  have h4 : z ≤ (u-y)+(u-x) := le_trans hzy (by omega)
  unfold StructuredMinrankCover.cost PairIncidenceArithmetic.schurCost
    PairIncidenceArithmetic.residualCost
  push_cast [Nat.cast_sub h1,Nat.cast_sub hc,Nat.cast_sub h2,Nat.cast_sub h3,
    Nat.cast_sub hxu,Nat.cast_sub hyu,Nat.cast_sub h4]
  ring

theorem cost_closed (k u G H c x y z : ℕ)
    (hG : 1 ≤ G) (hHk : H ≤ k) (hHu : H ≤ 2*u)
    (hgap : 2*G-1 ≤ k-H)
    (hr : c+x+y+z ≤ H) (hc : c ≤ k)
    (hx : x ≤ k-c) (hxu : x ≤ u)
    (hy : y ≤ k-c) (hyu : y ≤ u)
    (hzx : z ≤ u-x) (hzy : z ≤ u-y) :
    (StructuredMinrankCover.cost k u G c x y z : ℤ) ≤
      (H:ℤ)*(k+2*u)-(3*(H:ℤ)^2+3)/4 := by
  rw [cast_cost k u G c x y z hG hc hx hxu hy hyu hzx hzy]
  have hg : (2:ℤ)*G-1 ≤ (k:ℤ)-H := by
    have H₀ : ((2*G-1 : ℕ):ℤ) ≤ ((k-H : ℕ):ℤ) := by exact_mod_cast hgap
    push_cast [Nat.cast_sub (show 1 ≤ 2*G by omega),Nat.cast_sub hHk] at H₀
    exact H₀
  have hr' : (c:ℤ)+x+y+z ≤ H := by exact_mod_cast hr
  have hHk' : (H:ℤ) ≤ k := by exact_mod_cast hHk
  have hHu' : (H:ℤ) ≤ 2*u := by exact_mod_cast hHu
  exact PairIncidenceArithmetic.schur_closed_bound k u G H c x y z
    (by positivity) (by positivity) (by positivity) (by positivity)
    hHk' hHu' hg hr'

/-- The geometric structured exclusion with the exact closed
bound and equality at the external budget. -/
theorem radial_open {S U R : Type} {T : S → Type}
    [Fintype S] [∀ s,Fintype (T s)] [Fintype U] [Fintype R]
    (G H : ℕ) (hGpos : 1 ≤ G) (hG : ∀ s,Fintype.card (T s) ≤ G)
    (hAxis : Nonempty (StructuredMinrankCover.Axis T U))
    (hHk : H ≤ Fintype.card (StructuredMinrankCover.Marked T))
    (hHu : H ≤ 2*Fintype.card U)
    (hgap : 2*G-1 ≤ Fintype.card (StructuredMinrankCover.Marked T)-H)
    (hbudget : (H:ℤ)*((Fintype.card (StructuredMinrankCover.Marked T):ℤ)+
      2*Fintype.card U)-(3*(H:ℤ)^2+3)/4 ≤ Fintype.card R) :
    ∃ P : MvPolynomial (R × (StructuredMinrankCover.Axis T U ⊕
        StructuredMinrankCover.Axis T U)) ℂ,P ≠ 0 ∧
      ∀ v : R × (StructuredMinrankCover.Axis T U ⊕
          StructuredMinrankCover.Axis T U) → ℂ,eval v P ≠ 0 →
        ∀ M : Matrix (StructuredMinrankCover.Axis T U) (StructuredMinrankCover.Axis T U) ℂ,
          StructuredMinrankCover.carrier M → M.rank ≤ H →
          (∀ r,(∑ i,∑ j,M i j*v (r,.inl i)*v (r,.inr j))=0) → M=0 := by
  apply StructuredMinrankCover.radial_open (H:=H) G hG hAxis
  intro c x y z hr hc _ hx hxu hy hyu hzx hzy
  have HH := cost_closed (Fintype.card (StructuredMinrankCover.Marked T))
    (Fintype.card U) G H c x y z hGpos hHk hHu hgap hr hc hx hxu hy hyu hzx hzy
  exact_mod_cast HH.trans hbudget

#print axioms cast_cost
#print axioms cost_closed
#print axioms radial_open

end ResearchVerification.Friedland.SquareH2.StructuredClosedBudget
