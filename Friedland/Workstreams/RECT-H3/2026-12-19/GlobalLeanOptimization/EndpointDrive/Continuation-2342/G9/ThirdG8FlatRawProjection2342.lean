import ThirdG8PhysicalFlatBound2342
import ThirdG8GuardedRawProjection2342

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators

/-- For the actual G9 even ordinary singleton budget, all raw slot
production happens on the given roster. This supplies hBudget on each
positive flat rank stratum. No extra bridge is assumed. -/
theorem g8_flat_ordinary_raw_projection2342
    {K I J B : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq B]
    (r : ℕ) (hr : 0 < r) (s : ℕ) (part : ℕ → B) (sel : ℕ → Prop) [DecidablePred sel]
    (hFlat : ∀ i : Fin s,
      2 * (Finset.univ.filter fun j : Fin s => part i.val = part j.val).card ≤ r + 1)
    (hDemand : r * (Fintype.card I + Fintype.card J - r) - 1 <
      g8RawOrdinaryDemand2342 part sel s) :
    let n := s * (Fintype.card I + Fintype.card J)
    ∃ (e : ((Fin s × I) ⊕ (Fin s × J)) ≃ Fin n)
      (Q : MvPolynomial (Fin n) K), Q ≠ 0 ∧
      ∀ (M : Matrix I J K) X Y,
        M.rank = r → G7OriginalDiagonal M X Y → G7OriginalBlockStar M part sel X Y →
        eval (fun i => Sum.elim (fun p : Fin s × I => X p.1 p.2)
          (fun p : Fin s × J => Y p.1 p.2) (e.symm i)) Q = 0 := by
  obtain ⟨e,Q,hQ,h⟩ := g8_raw_projection_of_strict_guarded_budget2342 (K := K) (I := I) (J := J)
    r hr s part sel (fun _ _ _ => True) (by
      intro M X Y _ _ _ _ a _ row col cost hCost
      exact hDemand.trans_le (g8_guarded_flat_ordinary2342 part sel (a • M) row col X Y cost hCost
        (by simpa only [Fintype.card_fin] using hFlat)))
  exact ⟨e,Q,hQ,fun M X Y hR hD hS => h M X Y hR hD hS trivial⟩

#print axioms g8_flat_ordinary_raw_projection2342
end RectangularH3.ThirdG9
