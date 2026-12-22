import EarlyBalancedOwners100
import Mathlib.Data.Nat.ModEq

namespace RectangularH3.X2
open RectangularH3.EarlyTransport46

/-- The original §8.36 two adjacent balanced plane sizes control
i.Out=g.Next. The natural dimensions here are literal intersection
dimensions; the strict comparison is only needed when Ui is larger. -/
theorem x2_paper_floor_outgoing2159 {a b R : ℕ} (ha : 0 < a)
    (i g : Fin a) (hPair : b ≤ balancedOwner100 a R i +
      balancedOwner100 a R (finRotate a i))
    (hOut : b ≤ balancedOwner100 a R i +
      balancedOwner100 a R (finRotate a g)) :
    let M := balancedOwner100 a R
    let d := M i + M (finRotate a i) - b
    let o := M i + M (finRotate a g) - b
    M i ≤ M g + 1 ∧ d ≤ o+1 ∧ (M g < M i → d≤o) := by
  intro M d o
  have hi := balanced_owner_bounds100 ha (R:=R) i
  have hg := balanced_owner_bounds100 ha (R:=R) g
  have hin := balanced_owner_bounds100 ha (R:=R) (finRotate a i)
  have hgn := balanced_owner_bounds100 ha (R:=R) (finRotate a g)
  have hip := balanced_owner_pair_bounds100 ha (R:=R) i
  have hgp := balanced_owner_pair_bounds100 ha (R:=R) g
  dsimp [M,d,o]
  omega

/-- Literal §8.37 cut: p=M−q−e, q=y/d, r=y%d,
e=1 iff r>0. The (74) test is not strengthened in the zero-remainder
case. It supplies both guarded bank budgets and the strict spare
dimension used only when i.Out must also serve g.Next. -/
theorem x2_paper_floor_marked_inputs2159 {a b R y : ℕ} (ha : 0 < a)
    (i g : Fin a)
    (hPair : b ≤ balancedOwner100 a R i + balancedOwner100 a R (finRotate a i))
    (hOut : b ≤ balancedOwner100 a R i + balancedOwner100 a R (finRotate a g)) :
    let M := balancedOwner100 a R
    let d := M i + M (finRotate a i) - b
    let o := M i + M (finRotate a g) - b
    let q := y/d
    let r := y%d
    let e := if r=0 then 0 else 1
    let p := M i-q-e
    let K := b-M g
    let single := if r=0 then d else r
    2≤d →
    d<K →
    d < b-M (finRotate a g) →
    K+3≤p →
    (0<r → 2*d-r≤p) →
    p+q+e=M i ∧ y=q*d+r ∧ r<d ∧ (e=0 ↔ r=0) ∧
      single≤d ∧ 2*d-single≤p ∧ d<p ∧ d-single≤o ∧
      d+o≤M i ∧ M i≤M g+1 ∧
      (M g < M i → d-single<o ∧ d-single<K) := by
  intro M d o q r e p K single hD hK hOther hBasic hMarked
  obtain ⟨hGap,hOutD,hPositive⟩ := x2_paper_floor_outgoing2159 ha i g hPair hOut
  change M i ≤ M g+1 at hGap
  change d ≤ o+1 at hOutD
  change M g < M i → d≤o at hPositive
  have hr : r < d := Nat.mod_lt y (by omega)
  have hy : y = q*d+r := by
    change y = (y/d)*d+y%d
    simpa only [Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div y d).symm
  have hCap : d+o≤M i := by
    change d+(M i+M (finRotate a g)-b)≤M i
    omega
  have hp : p+q+e=M i := by
    change M i-q-e+q+e=M i
    change K+3≤M i-q-e at hBasic
    omega
  refine ⟨hp,hy,hr,?_,?_,?_,by omega,?_,hCap,hGap,?_⟩
  · by_cases h : r=0 <;> simp [e,h]
  · by_cases h : r=0
    · simp [single,h]
    · simp only [single,if_neg h]
      exact hr.le
  · by_cases h : r=0
    · simp only [single,if_pos h]
      omega
    · simp only [single,if_neg h]
      exact hMarked (by omega)
  · by_cases h : r=0
    · simp [single,h]
    · simp only [single,if_neg h]
      omega
  · intro h
    have ho := hPositive h
    by_cases hz : r=0
    · simp only [single,if_pos hz,Nat.sub_self]
      omega
    · simp only [single,if_neg hz]
      omega

#print axioms x2_paper_floor_outgoing2159
#print axioms x2_paper_floor_marked_inputs2159
end RectangularH3.X2
