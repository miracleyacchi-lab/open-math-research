import PencilTriGrid
import PencilWideGate
import Plateau

namespace RectangularH3.ShortPencil.Tri
open scoped Nat

def Gate (a b c r : ℕ) : Prop :=
  7≤a ∧ 7≤b ∧ a%3=1 ∧ b%3=1 ∧ c%3=0 ∧ c/3*7≤r ∧ 3*(a*b)≤3*r+7*L a b

def Certified (a b c : ℕ) : Prop :=
  let r := expected a b c
  Gate a b c r ∨ Gate a c b r ∨ Gate b c a r

instance (a b c r : ℕ) : Decidable (Gate a b c r) := by unfold Gate; infer_instance

instance (a b c : ℕ) : Decidable (Certified a b c) := by unfold Certified; infer_instance

theorem grid_gate {a b c r : ℕ} (h : Gate a b c r) : GridSpan a b c r := by
  obtain ⟨ha,hb,ha',hb',hc,hn,hB⟩ := h
  let d := (a-7)/3
  let f := (b-7)/3
  let n := c/3
  have hA : a=7+3*d := by dsimp [d]; omega
  have hB' : b=7+3*f := by dsimp [f]; omega
  have hC : c=3*n := by dsimp [n]; omega
  rw [hA,hB',hC]
  exact grid_tri hn (by rwa [← hA,← hB'])

theorem certified_grid {a b c : ℕ} (h : Certified a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact grid_gate h
  · exact Boundary.Matching.swap_last (grid_gate h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (grid_gate h))

theorem perfect_family (k : ℕ) :
    let b := 6*k+7
    let c := 12*k+9
    Strict 7 b c ∧ ¬ Wide.Certified 7 b c ∧ 7*b*c=(7+b+c-2)*expected 7 b c ∧
      Certified 7 b c := by
  intro b c
  let n := 4*k+3
  let r := 7*n
  have hb : b=6*k+7 := rfl
  have hc : c=12*k+9 := rfl
  have hn : c=3*n := by dsimp [n]; omega
  have hL : L 7 b=6*k+12 := by unfold L; omega
  have hD : 7+b+c-2=3*n+L 7 b := by omega
  have hDb : 3*n+ L 7 b=3*b := by dsimp [n]; omega
  have hR : 7*b*c = (7+b+c-2)*r := by rw [hD,hDb,hn]; dsimp [r]; ring
  have hr : expected 7 b c=r := by
    unfold expected
    have hp : 0<r := by dsimp [r,n]; omega
    refine (ceil_eq_iff (by omega : 0<7+b+c-2) hp).2 ⟨?_,hR.le⟩
    rw [hR]
    exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hp (by decide)) (by omega)
  have hs : Strict 7 b c := by
    refine ⟨by decide, by omega, by omega,?_⟩
    unfold Upper
    rw [show b-1=6*k+6 by omega,show 7-1=6 by decide]
    rw [Nat.mul_add,Nat.mul_comm 6 (6*k),Nat.mul_assoc]
    omega
  refine ⟨hs,?_, by rw [hr]; exact hR,Or.inl ?_⟩
  · unfold Wide.Certified Wide.Gate
    omega
  · refine ⟨by decide,by omega,by decide,by omega,by omega,?_,?_⟩
    · rw [hr]
      dsimp [r]
      rw [show c/3=n by omega,Nat.mul_comm]
    · rw [hr,hL,hb]
      dsimp [r,n]
      omega

#print axioms certified_grid
#print axioms perfect_family
end RectangularH3.ShortPencil.Tri
