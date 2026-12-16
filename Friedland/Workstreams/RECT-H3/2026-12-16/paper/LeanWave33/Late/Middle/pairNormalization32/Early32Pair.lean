import Early32PlateauCore
import OddTailGate21

/-!
# No redundant search on two-slice gates

Although an even two-slice witness upstairs may add a point missing
from the even test below, the union with the optimal odd-tail test
already contains every point that can be gained this way.
-/
namespace RectangularH3.SubmissionWave32
open ShortPencil

private theorem cost_second {a x y q r : ℕ} (ha : 2 ≤ a) (hq : q ≤ a) (h : x ≤ y)
    (cost : 2*(a*y) ≤ 2*r+q*L a y) :
    2*(a*x) ≤ 2*r+q*L a x := by
  have l : L a y = L a x + (y-x) := by unfold L; omega
  have m : a*y = a*x+a*(y-x) := by rw [← Nat.mul_add, Nat.add_sub_of_le h]
  have p := Nat.mul_le_mul_right (y-x) hq
  rw [l, m, Nat.mul_add q] at cost
  omega

/-- The same q pair owners suffice in one spare plane. -/
private theorem single_cost {a b q r : ℕ} (hab : a ≤ b) (hq : 3 ≤ q) (ha : q ≤ a)
    (cost : 2*(a*b) ≤ 2*r+q*L a b) :
    (a-q)*(b-q) ≤ r-q := by
  have hx : a - q + q = a := Nat.sub_add_cancel ha
  have hy : b - q + q = b := Nat.sub_add_cancel (ha.trans hab)
  have hz : L a b + 2 = a + b := by unfold L; omega
  have id : 2*(a*b) = 2*((a-q)*(b-q))+2*q+q*L a b+q*((a-q)+(b-q)) := by
    calc
      _ = 2*((a-q+q)*(b-q+q)) := by rw [hx,hy]
      _ = 2*((a-q)*(b-q))+q*((a-q+q)+(b-q+q))+q*((a-q)+(b-q)) := by ring
      _ = _ := by rw [hx,hy,←hz]; ring
  omega

abbrev Both32 (a b c r : ℕ) : Prop := Wide.Gate a b c r ∨ Wide.OddGate a b c r

theorem project_third32 {a b c t r : ℕ} (hc : 2 ≤ c) (ht : c ≤ t)
    (p : Both32 a b t r) : Both32 a b c r := by
  rcases ht.eq_or_lt with h|h
  · rwa [h]
  have budget : a ≤ b ∧ ∃ q, 3 ≤ q ∧ q ≤ a ∧ t/2*q ≤ r ∧ 2*(a*b) ≤ 2*r+q*L a b := by
    rcases p with even | ⟨_,odd⟩
    · obtain ⟨hab,_,_,q,hq,ha,hm,cost⟩ := Wide.gate_iff.mp even
      exact ⟨hab,q,hq,ha,hm,cost⟩
    · obtain ⟨_,hab,q,s,hq,ha,_,cost,hm,_⟩ := Wide.odd_budget_optimal.mp odd
      exact ⟨hab,q,hq,ha,by omega,cost⟩
  obtain ⟨hab,q,hq,ha,hm,cost⟩ := budget
  by_cases even : c%2=0
  · exact .inl (Wide.gate_iff.mpr ⟨hab,hc,even,q,hq,ha,
      (Nat.mul_le_mul_right q (by omega : c/2 ≤ t/2)).trans hm,cost⟩)
  · have slots := (Nat.mul_le_mul_right q (by omega : c/2+1 ≤ t/2)).trans hm
    rw [Nat.add_mul, Nat.one_mul] at slots
    exact .inr ⟨by omega, Wide.odd_budget_optimal.mpr
      ⟨by omega,hab,q,q,hq,ha,ha,cost,slots,single_cost hab hq ha cost⟩⟩

theorem project_second32 {a b c t r : ℕ} (hac : a ≤ c) (ht : c ≤ t)
    (p : Both32 a t b r) : Both32 a c b r := by
  rcases p with even|⟨odd,ho⟩
  · obtain ⟨_,hb,he,q,hq,ha,hm,cost⟩ := Wide.gate_iff.mp even
    exact .inl (Wide.gate_iff.mpr
      ⟨hac,hb,he,q,hq,ha,hm,cost_second (by omega) ha ht cost⟩)
  · obtain ⟨hn,_,q,s,hq,ha,hs,cost,hm,hl⟩ := Wide.odd_budget_optimal.mp ho
    exact .inr ⟨odd,Wide.odd_budget_optimal.mpr
      ⟨hn,hac,q,s,hq,ha,hs,cost_second (by omega) ha ht cost,hm,
       (Nat.mul_le_mul_left (a-s) (Nat.sub_le_sub_right ht s)).trans hl⟩⟩

abbrev Pair32 (a b c : ℕ) := Wide.Certified a b c ∨ Wide.OddCertified a b c

private theorem rearrange32 {a b c : ℕ} :
    Pair32 a b c ↔
      Both32 a b c (expected a b c) ∨ Both32 a c b (expected a b c) ∨
        Both32 b c a (expected a b c) := by
  constructor
  · rintro ((h|h|h)|(h|h|h))
    · exact .inl (.inl h)
    · exact .inr (.inl (.inl h))
    · exact .inr (.inr (.inl h))
    · exact .inl (.inr h)
    · exact .inr (.inl (.inr h))
    · exact .inr (.inr (.inr h))
  · rintro ((h|h)|(h|h)|(h|h))
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · exact .inr (.inr (.inr h))

theorem lift_pair_iff32 {a b c : ℕ} (hs : Strict a b c) :
    Lift Pair32 a b c ↔ Pair32 a b c := by
  constructor
  · rintro ⟨t,ht,he,p⟩
    have ha := hs.first
    have hab := hs.ordered₁
    have hb := hs.ordered₂
    rw [rearrange32,he]
    rcases rearrange32.mp p with h|h|h
    · exact .inl (project_third32 (by omega) ht h)
    · exact .inr (.inl (project_second32 (by omega) ht h))
    · exact .inr (.inr (project_second32 (by omega) ht h))
  · exact fun p => ⟨c,le_rfl,rfl,p⟩

/-- In a disjunctive selector the pair test can be done once at the
original point, before any scan of the other predicates. -/
theorem trim_pair32 {a b c : ℕ} (hs : Strict a b c) (W : ℕ → ℕ → ℕ → Prop) :
    Lift (fun a b c => Pair32 a b c ∨ W a b c) a b c ↔
      Pair32 a b c ∨ Lift W a b c := by
  constructor
  · rintro ⟨t,ht,he,h|h⟩
    · exact .inl ((lift_pair_iff32 hs).mp ⟨t,ht,he,h⟩)
    · exact .inr ⟨t,ht,he,h⟩
  · rintro (p|⟨t,ht,he,h⟩)
    · exact ⟨c,le_rfl,rfl,.inl p⟩
    · exact ⟨t,ht,he,.inr h⟩

#print axioms lift_pair_iff32
#print axioms trim_pair32
end RectangularH3.SubmissionWave32
