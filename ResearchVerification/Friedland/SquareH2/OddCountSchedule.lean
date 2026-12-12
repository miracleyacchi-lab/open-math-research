import ResearchVerification.Friedland.SquareH2.OddPairScheduleRealization
import ResearchVerification.Friedland.SquareH2.EvenCountSchedule
import ResearchVerification.Friedland.TripleLowRankCover

/-! Exact numeric certificate for the existing odd grouped allocation:
one three-plane head, followed by pair blocks. This is a finite
arithmetic statement, not a claim of a verified triple detector.
The pair conditions invoke the same literal group count realization
as in the even proof. -/

namespace ResearchVerification.Friedland.SquareH2.OddCountSchedule

open SquareWidthAnchors EvenCountSchedule
open ScheduleLabelRealization GroupedPolynomialAssembly
open scoped BigOperators Nat

variable {s : ℕ}

def pairNumeric (C : Counts s) (m : ℕ) (i : Fin s) (Gin Gout H : ℕ) : Prop :=
  let k := marks C i
  let B := nextSize C i
  let r := expected (2*s+1) m
  let u := m-k
  let E := r-B-k
  k ≤ m ∧ B ≤ m ∧ inBound C i Gin ∧ outBound C i Gout ∧
    (u+Gin)^2-Gin ≤ E ∧
    2*(m*m-r)+incoming C i ≤ k*(2*m-2)+nextCarry C i ∧
    0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
    (H*(2*m-H) ≤ r-B ∨ closedCost k u Gin H E ∨ exactCost k u Gin H E)

instance (C : Counts s) (m : ℕ) (i : Fin s) (Gin Gout H : ℕ) :
    Decidable (pairNumeric C m i Gin Gout H) := by
  unfold pairNumeric
  infer_instance

def tripleRank (m r0 H : ℕ) : Prop :=
  0 < H ∧ H < m ∧ 3*m+2 ≤ r0 ∧
    (H*(2*m-H) ≤ r0 ∨ TripleLowRankCover.budget m H ≤ 2*(r0-m) ∨
      (4*m-4 ≤ r0 ∧ TripleLowRankCover.budget m H ≤ 3*(r0-m)))

instance (m r0 H : ℕ) : Decidable (tripleRank m r0 H) := by
  unfold tripleRank
  infer_instance

/-- All arithmetic assumptions of the triple head, including the
overmark range and the original exact residual radial budget. -/
def headNumeric (C : Counts s) (m : ℕ) (i : Fin s) (G H : ℕ) : Prop :=
  let k := marks C i
  let B := nextSize C i
  let r := expected (2*s+1) m
  m ≤ k ∧ 2*k ≤ 3*m-2 ∧ k+B ≤ r ∧ B ≤ m ∧
    inBound C i 1 ∧ outBound C i G ∧
    3*(m*m-r) ≤ k*(2*m-2)+nextCarry C i ∧
    (B=0 ∨ (2*G ≤ H ∧ tripleRank m (r-B) H))

instance (C : Counts s) (m : ℕ) (i : Fin s) (G H : ℕ) :
    Decidable (headNumeric C m i G H) := by
  unfold headNumeric
  infer_instance

def Valid (s m : ℕ) (hs : 0 < s) (rows : Array (Array ℕ)) : Prop :=
  let C := counts s rows
  let Gin := parameter s 6 rows
  let Gout := parameter s 7 rows
  let H := parameter s 8 rows
  (∑ i,marks C i)=expected (2*s+1) m ∧
    headNumeric C m ⟨0,hs⟩ (Gout ⟨0,hs⟩) (H ⟨0,hs⟩) ∧
    ∀ i : Fin s,0 < i.val → pairNumeric C m i (Gin i) (Gout i) (H i)

theorem actual_pair_gate (C : Counts s) (m : ℕ) (i : Fin s) (Gin Gout H : ℕ)
    (h : pairNumeric C m i Gin Gout H) :
    EvenScheduleRealization.Gate (EvenCountSchedule.owner C) (size C) (2*s+1) m i.val := by
  obtain ⟨hk,hs⟩ := own_counts C i
  obtain ⟨hb,ht⟩ := out_counts C i
  obtain ⟨hn,hq,hgin,hgout,hcarrier,hcarry,hpos,hmax,hneed,hg⟩ := h
  refine ⟨by rw [hk]; exact hn,by rw [hb]; exact hq,?_⟩
  refine ⟨Gin,Gout,H,own_bound C i Gin hgin,out_bound C i Gout hgout,?_,?_,
    hpos,hmax,hneed,?_⟩
  · rw [hk,hb]
    exact hcarrier
  · rw [hk,hs,ht]
    exact hcarry
  · rw [hk,hb]
    rcases hg with ha|hclosed|hexact
    · exact Or.inl ha
    · right
      intro c x y z hr hc _ hx hxu hy hyu hzx hzy
      obtain ⟨hG,hHk,hHu,hgap,hE⟩ := hclosed
      have HH := StructuredClosedBudget.cost_closed _ _ Gin H c x y z
        hG hHk hHu hgap hr hc hx hxu hy hyu hzx hzy
      exact_mod_cast HH.trans hE
    · right
      intro c x y z hr hc h0 hx hxu hy hyu hzx hzy
      exact hexact ⟨c,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
        hr hc h0 hx hxu hy hyu hzx hzy

/-- Every positive block of a valid odd certificate has an actual
local witness; the common triple witness is still a stated premise.
No rank or compatibility condition on other blocks remains. -/
theorem bounded_of_valid_head (s m : ℕ) (hs : 0 < s)
    (ha : 8 ≤ 2*s+1) (hm : 2*s+1 ≤ m)
    (rows : Array (Array ℕ)) (h : Valid s m hs rows)
    (hhead : let C := counts s rows
      ∃ v : P (Fin (2*s+1)) (Fin m) (Fin m)
          (Points (size C)) (Groups C) → ℂ,
        Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
          OddPairScheduleRealization.block
          (ScheduleLabelRealization.owner (EvenCountSchedule.owner C) (size C))
          Sigma.fst (code (Points (size C))) 0).map (MvPolynomial.eval v)).mulVec) :
    BoundedSquare (2*s+1) m := by
  classical
  let C := counts s rows
  obtain ⟨hr,_,hp⟩ := h
  have ht : Nat.card (Points (size C))=expected (2*s+1) m := by
    rw [total_count]
    exact hr
  apply OddPairScheduleRealization.bounded_of_head (EvenCountSchedule.owner C)
    (size C) m ha hm ht hhead
  intro i hi
  exact actual_pair_gate C m i (parameter s 6 rows i) (parameter s 7 rows i)
    (parameter s 8 rows i) (hp i hi)

#print axioms actual_pair_gate
#print axioms bounded_of_valid_head

end ResearchVerification.Friedland.SquareH2.OddCountSchedule
