import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace RectangularH3.OddBudget2342
open scoped Nat

def oddUp (k : ℕ) : ℕ := 2*(k/2)+1

def minOwners (a b L r : ℕ) : ℕ := oddUp (max 3 ((2*(a*b)-2*r) ⌈/⌉ L))

def maxSingleton (a n r t : ℕ) : ℕ := min a (r-n*t)

theorem oddUp_spec (k : ℕ) :
    k≤oddUp k ∧ oddUp k % 2=1 ∧
      ∀ j, k≤j → j%2=1 → oddUp k≤j := by
  unfold oddUp
  refine ⟨by omega,by omega,?_⟩
  intro j hkj hj
  omega

private theorem uncovered_cost_antitone {a b u v : ℕ} (hu : u≤v) (hv : v≤a)
    (hab : a≤b) :
    (a-v)*(b-v)+v ≤ (a-u)*(b-u)+u := by
  let d := v-u
  let x := a-v
  let y := b-v
  have ha' : a-u=x+d := by dsimp [x,d]; omega
  have hb' : b-u=y+d := by dsimp [y,d]; omega
  have hv' : v=u+d := by dsimp [d]; omega
  have hd : d≤d*d := by
    by_cases hh : d=0
    · simp [hh]
    · simpa only [Nat.mul_one] using Nat.mul_le_mul_left d (show 1≤d by omega)
  change x*y+v ≤ (a-u)*(b-u)+u
  rw [ha',hb',hv']
  calc
    x*y+(u+d) ≤ x*y+(u+d*d) := by
      exact Nat.add_le_add_left (Nat.add_le_add_left hd _) _
    _ ≤ (x*y+(u+d*d))+(x*d+d*y) := Nat.le_add_right _ _
    _ = (x+d)*(y+d)+u := by ring

theorem canonical_odd_budget (a b L n r : ℕ) (hL : 0<L) (hab : a≤b) :
    (∃ t u : ℕ, 3≤t ∧ t%2=1 ∧ t≤a ∧ n*t+u≤r ∧
          2*(a*b)≤2*r+t*L ∧ u≤a ∧ (a-u)*(b-u)≤r-u) ↔
    let t := minOwners a b L r
    let u := maxSingleton a n r t
    t≤a ∧ n*t≤r ∧ (a-u)*(b-u)≤r-u := by
  let t₀ := minOwners a b L r
  let u₀ := maxSingleton a n r t₀
  have ht := oddUp_spec (max 3 ((2*(a*b)-2*r) ⌈/⌉ L))
  change max 3 ((2*(a*b)-2*r) ⌈/⌉ L)≤t₀ ∧ t₀%2=1 ∧
    (∀ j, max 3 ((2*(a*b)-2*r) ⌈/⌉ L)≤j → j%2=1 → t₀≤j) at ht
  have ht₃ : 3≤t₀ := Nat.le_trans (Nat.le_max_left _ _) ht.1
  have hc₀ : 2*(a*b)≤2*r+t₀*L := by
    have he : (2*(a*b)-2*r) ⌈/⌉ L ≤ t₀ :=
      Nat.le_trans (Nat.le_max_right _ _) ht.1
    have hm := (ceilDiv_le_iff_le_mul hL).mp he
    rw [Nat.mul_comm L t₀] at hm
    omega
  change _ ↔ t₀≤a ∧ n*t₀≤r ∧ (a-u₀)*(b-u₀)≤r-u₀
  constructor
  · rintro ⟨t,u,ht₁,ho,ha,hmark,hrow,hu,hsolo⟩
    have hb : (2*(a*b)-2*r) ⌈/⌉ L ≤ t := (ceilDiv_le_iff_le_mul hL).mpr (by
      rw [Nat.mul_comm L t]
      omega)
    have hmin : t₀≤t := ht.2.2 _ (Nat.max_le.mpr ⟨ht₁,hb⟩) ho
    have hp : n*t₀≤n*t := Nat.mul_le_mul_left _ hmin
    have hu' : u≤u₀ := by
      dsimp [u₀,maxSingleton]
      exact Nat.le_min.mpr ⟨hu,by omega⟩
    have hua : u₀≤a := Nat.min_le_left _ _
    have hur : u₀≤r := Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)
    have hh := uncovered_cost_antitone hu' hua hab
    exact ⟨Nat.le_trans hmin ha,by omega,by omega⟩
  · intro ⟨ha,hm,hs⟩
    have hu : u₀≤a := Nat.min_le_left _ _
    have hpool : u₀≤r-n*t₀ := Nat.min_le_right _ _
    exact ⟨t₀,u₀,ht₃,ht.2.1,ha,by omega,hc₀,hu,hs⟩

#print axioms canonical_odd_budget

end RectangularH3.OddBudget2342
