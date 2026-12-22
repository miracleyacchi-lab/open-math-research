import PureCanonicalActive2253
import ThirdPurePlanOfGroupedNext
import OuterShiftBudget2033
import ThirdOfficialAfterRestored387Ends

namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

/-- All label allocations of a single actual width are grouped once, per
receiver. The index j.val is the width itself, not an arbitrary class name;
there is exactly one class for each width value. -/
def groupedQuota0411 {a n : ℕ} (d : Fin a → Fin n) (A : Fin a → Fin a → ℕ)
    (j : Fin n) (g : Fin a) : ℕ :=
  ∑ i : Fin a, if d i=j then A i g else 0

theorem grouped_quota_exact0411 {a n : ℕ} (d : Fin a → Fin n) (A : Fin a → Fin a → ℕ)
    (j : Fin n) (g : Fin a) :
    (∑ i : {i : Fin a // d i=j}, A i.val g)=groupedQuota0411 d A j g := by
  classical
  rw [←Finset.subtype_univ (fun i : Fin a => d i=j),
    Finset.sum_subtype_eq_sum_filter (A · g),Finset.sum_filter]
  rfl

/-- Fully arithmetic grouped-packet gate. Each edge denotes all distinct
original marks assigned to that destination. Row sums conserve all source
labels, and the target width totals are definitionally derived from these
same assignments. A nonzero edge pays its actual packet minimum. -/
def GroupedBudget0411 {a n : ℕ} (b c r : ℕ) (M : Fin a→ℕ)
    (d : Fin a→Fin n) (A : Fin a→Fin a→ℕ) : Prop :=
  (∑ i,M i)=r ∧
  (∀ i,(∑ g,A i g)=M i) ∧
  (∀ i g,A i g=0 ∨ (d i).val+1≤A i g) ∧
  (∀ i g,0<A i g → i≠g ∧ finRotate a i≠g) ∧
  (∀ g,M g≤b) ∧
  (∀ g,M g+M ((finRotate a).symm g)<c) ∧
  (∀ g,b≤M g+M ((finRotate a).symm g)) ∧
  (∀ i,b-M (finRotate a i)+(d i).val=M i) ∧
  (∀ g j,0<groupedQuota0411 d A j g → 2*j.val+1≤c-(M g+M ((finRotate a).symm g))) ∧
  (∀ g,let t:=c-(M g+M ((finRotate a).symm g))
    (∑ j : Fin n,(j.val+1)*((groupedQuota0411 d A j g+t-1)/t))≤b-M g) ∧
  (∀ g,let t:=c-(M g+M ((finRotate a).symm g))
    ((((b-M g)*t : ℕ):ℤ)-((r-M g-M ((finRotate a).symm g):ℕ):ℤ))≤
      ∑ j : Fin n,(j.val*groupedQuota0411 d A j g : ℕ))

def ActiveGroupedGate0411 (a b c r : ℕ) : Prop :=
  ∃ M : Fin a→ℕ, ∃ n : ℕ, ∃ d : Fin a→Fin n, ∃ A : Fin a→Fin a→ℕ,
    GroupedBudget0411 b c r M d A

/-- Arbitrary number of receivers per source; every finite class is
compiled to actual physical packets by the accepted route compiler. -/
theorem grid_of_grouped_budget0411 {a b c r n : ℕ} (ha : 3≤a)
    (M : Fin a→ℕ) (d : Fin a→Fin n) (A : Fin a→Fin a→ℕ)
    (h : GroupedBudget0411 b c r M d A) : GridSpan a b c r := by
  obtain ⟨hr,hrow,hsizes,hlegal,hM,hct,hfull,hclass,hsize,hK,hX⟩ := h
  let p := purePlans98_of_grouped_next d A M (groupedQuota0411 d A) Fin.val
    (fun i g => i≠g ∧ finRotate a i≠g) hrow (grouped_quota_exact0411 d A) hsizes hlegal
  apply grid_of_canonical_pure_physical_plan_active2253 ha M
    (roster_of_count102 M hr) d (groupedQuota0411 d A) Fin.val p hM hct hfull hclass hsize hK
  intro g
  rw [hr]
  exact hX g

theorem grid_of_active_grouped_gate0411 {a b c r : ℕ} (ha : 3≤a)
    (H : ActiveGroupedGate0411 a b c r) : GridSpan a b c r := by
  obtain ⟨M,n,d,A,h⟩ := H
  exact grid_of_grouped_budget0411 ha M d A h

def activeGroupedHit0411 : Scope :=
  fun a b c => ActiveGroupedGate0411 a b c (expected a b c)

theorem valid_active_grouped0411 : Valid activeGroupedHit0411 := by
  intro a b c hs hp
  exact grid_of_active_grouped_gate0411 (by have:=hs.first;omega) hp

#print axioms grouped_quota_exact0411
#print axioms grid_of_grouped_budget0411
#print axioms valid_active_grouped0411
end RectangularH3.Backwards107
