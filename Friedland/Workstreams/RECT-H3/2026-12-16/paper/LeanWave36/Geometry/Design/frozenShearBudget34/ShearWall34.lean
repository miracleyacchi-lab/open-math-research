import Lean.Elab.Tactic.Grind
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.AC.Main

/-! An exact width bound for the sharp sheared residue, without a
finite upper bound on either free axis. The only finite split is on
nine values of the two integer differences w and x. -/
namespace RectangularH3.PencilBudget31


theorem shifted_wall (x v : Nat) :
    2*(14+3*v+3*x)*(13+3*v+2*x)+85 =
    (3*v+11)*(37+3*v+10*x)+3*(14+3*v+3*x)+9*v*v+9*v+12*x*x+15*x := by grind

theorem lower_separation {x w : Nat} (hx : 1≤x) (hw : 4≤w) (hg : 7≤w ∨ 4≤x)
    {z a q t : Nat} (hqa : q=a+x) (hqt : q+1=3*t) (hqw : q+1=3*(w+x))
    (hza : z+2*q=3*a) :
    z*(3*t+7*x+15)+3*q+3≤2*q*a := by
  let X := x-1
  let V := w-4
  have he := shifted_wall X V
  have hX : X+1=x := by unfold X;omega
  have hV : V+4=w := by unfold V;omega
  rw [show 14+3*V+3*X=q by omega,show 13+3*V+2*X=a by omega,
    show 3*V+11=z by omega,show 37+3*V+10*X=3*t+7*x+15 by omega] at he
  rcases hg with h|h
  · have ht := Nat.mul_le_mul_right V (show 27≤9*V by omega)
    omega
  have ht := Nat.mul_le_mul_right X (show 36≤12*X by omega)
  omega

theorem budget_small {x w a b c L q S K : Nat}
    (hx : 1≤x) (hw : 4≤w) (h1 : w≤6) (h2 : x≤3)
    (hqa : q=a+x) (hqw : q+1=3*(w+x))
    (hL : L=a+b-2) (hc : L<c) (hc₃ : c%3=1)
    (hK : K=(w+2*x+1)/2)
    (hbase : 3*a*b+S=q*(L+c)+1) :
    12*K+6*(K%2)≤L+4*S := by
  have X : x=1 ∨ x=2 ∨ x=3 := by omega
  have W : w=4 ∨ w=5 ∨ w=6 := by omega
  rcases W with h|h|h <;> rcases X with g|g|g
  · rw [show a=13 by omega,show q=14 by omega] at hbase
    omega
  · rw [show a=15 by omega,show q=17 by omega] at hbase
    omega
  · rw [show a=17 by omega,show q=20 by omega] at hbase
    omega
  · rw [show a=16 by omega,show q=17 by omega] at hbase
    omega
  · rw [show a=18 by omega,show q=20 by omega] at hbase
    omega
  · rw [show a=20 by omega,show q=23 by omega] at hbase
    omega
  · rw [show a=19 by omega,show q=20 by omega] at hbase
    omega
  · rw [show a=21 by omega,show q=23 by omega] at hbase
    omega
  · rw [show a=23 by omega,show q=26 by omega] at hbase
    omega


#print axioms shifted_wall
#print axioms lower_separation
#print axioms budget_small
end RectangularH3.PencilBudget31
