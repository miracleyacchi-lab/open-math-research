import PencilWideBudget

namespace RectangularH3.ShortPencil.Wide
open scoped Nat

/-- A budget test for an odd axis: reserve the smallest admissible
uniform two-slice owner count and put the spare labels in the last plane. -/
def oddOwners (a b r : ℕ) : ℕ := max 3 (((2*(a*b-r)) ⌈/⌉ (L a b)))
def oddLast (a b n r : ℕ) : ℕ := min a (r-n*oddOwners a b r)

def OddBudget (a b n r : ℕ) : Prop :=
  0<n ∧ a≤b ∧ oddOwners a b r≤a ∧
  2*(a*b)≤2*r+oddOwners a b r*L a b ∧
  n*oddOwners a b r+oddLast a b n r≤r ∧
  (a-oddLast a b n r)*(b-oddLast a b n r)≤r-oddLast a b n r

instance (a b n r : ℕ) : Decidable (OddBudget a b n r) := by
  unfold OddBudget
  infer_instance

theorem last_need_antitone {a b s u : ℕ} (hab : a≤b) (hs : s≤u) (hu : u≤a) :
    (a-u)*(b-u)+u ≤ (a-s)*(b-s)+s := by
  let d := u-s
  have h₁ : (a-u)+d=a-s := by dsimp [d];omega
  have h₂ : (b-u)+d=b-s := by dsimp [d];omega
  have h₃ : d+s=u := by dsimp [d];omega
  have hsq : d≤d*d := by
    by_cases h : d=0
    · simp [h]
    · simpa using Nat.mul_le_mul_right d (show 1≤d by omega)
  have hP : (a-u)*(b-u)+d≤((a-u)+d)*((b-u)+d) := by
    calc
      _ ≤ (a-u)*(b-u)+d*d := Nat.add_le_add_left hsq _
      _ ≤ _ := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add];omega
  calc
    _ = ((a-u)*(b-u)+d)+s := by rw [Nat.add_assoc,h₃]
    _ ≤ _ := by simpa only [h₁,h₂] using Nat.add_le_add_right hP s

theorem odd_budget_optimal {a b n r : ℕ} :
    OddBudget a b n r ↔
      0<n ∧ a≤b ∧ ∃ t s, 3≤t ∧ t≤a ∧ s≤a ∧
        2*(a*b)≤2*r+t*L a b ∧ n*t+s≤r ∧ (a-s)*(b-s)≤r-s := by
  constructor
  · rintro ⟨hn,hab,ha,hB,hslots,hC⟩
    exact ⟨hn,hab,oddOwners a b r,oddLast a b n r,le_max_left _ _,ha,min_le_left _ _,hB,hslots,hC⟩
  · rintro ⟨hn,hab,t,s,h3,ht,hs,hB,hslots,hC⟩
    have hL : 0<L a b := by unfold L;omega
    have htarget : 2*(a*b-r)≤t*L a b := by omega
    have hc : ((2*(a*b-r)) ⌈/⌉ (L a b)) ≤ t :=
      (ceilDiv_le_iff_le_mul hL).mpr (by simpa only [Nat.mul_comm (L a b) t] using htarget)
    have hmin : oddOwners a b r≤t := max_le h3 hc
    have hT : 2*(a*b-r)≤oddOwners a b r*L a b := by
      have hce : ((2*(a*b-r)) ⌈/⌉ (L a b)) ≤ oddOwners a b r := le_max_right _ _
      simpa only [Nat.mul_comm (L a b)] using (ceilDiv_le_iff_le_mul hL).mp hce
    have hR : n*oddOwners a b r≤n*t := Nat.mul_le_mul_left _ hmin
    have hsm : s≤oddLast a b n r := le_min hs (by omega)
    have hsa : oddLast a b n r≤a := min_le_left _ _
    have hsR : oddLast a b n r≤r-n*oddOwners a b r := min_le_right _ _
    have hC' := last_need_antitone hab hsm hsa
    exact ⟨hn,hab,hmin.trans ht,by omega,by omega,by omega⟩

#print axioms last_need_antitone
#print axioms odd_budget_optimal
end RectangularH3.ShortPencil.Wide
