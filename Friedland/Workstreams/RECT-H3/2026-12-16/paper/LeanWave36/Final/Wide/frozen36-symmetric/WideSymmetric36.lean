import WideSingle36

/-! A second unbounded-density chart. Its rate is (h+1)(w+1)/(h+w+1),
with no upper bound on this fraction as h,w vary. No guessed rank
hypothesis appears: the residual B slab is filled by pure columns. -/
namespace RectangularH3.Wide29
open Split26
variable {h w e a u : ℕ}

theorem column_array (hu : u≤a) (w e : ℕ) :
    NatRealized a w e 0 0 (e*(a-u)) (u*w) := by
  have col : NatRealized a w 1 0 0 (a-u) (u*w) := by
    apply pure_one
    rw [show a-(a-u)=u by omega,Nat.mul_comm]
  induction e with
  | zero => rw [Nat.zero_mul];exact emptyC ..
  | succ n ih =>
    rw [Nat.succ_mul]
    exact pure_join ih col

theorem symmetric_piece (he : 2≤e) (h w : ℕ) :
    ∃ y : ℕ, Ribbon (e*h+2) (h+w+1) ((h+1)*(w+1)) e (h+1) y := by
  let T := e*(e*h+2-(h+1))
  let y := T-(h+1)
  have h₂ := Nat.mul_le_mul_right h he
  have hu : h+1≤e*h+2 := by omega
  have hT : T+e*(h+1)=e*(e*h+2) := by
    unfold T
    rw [←Nat.mul_add,Nat.sub_add_cancel hu]
  have hv : h+1≤T :=
    (show h+1≤e*h+2-(h+1) by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hy : y+(h+1)=T := Nat.sub_add_cancel hv
  have hm : h+1≤(h+1)*(w+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hp : (h+1)*(w+1)≤(h+w+1)*(e*h+2) := by
    rw [Nat.mul_comm (h+1) (w+1)]
    exact Nat.mul_le_mul (by omega) hu
  refine ⟨y,hm,?_,?_⟩
  · rw [Nat.add_sub_cancel]
    apply Nat.add_right_cancel (m:=(h+1)*(w+1)*e)
    calc
      _ = (h+w+1)*(y+(h+1)+e*(h+1)) := by ring
      _ = (h+w+1)*(e*h+2)*e := by rw [hy,hT];ring
      _ = _ := by rw [←Nat.add_mul,Nat.sub_add_cancel hp]
  · have ht : T=(e*h+2-1)*(e-1)+1 := by
      have h₁ : (e*h+1)*(e-1)+(e*h+1)=(e*h+1)*e := by
        rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
      rw [show e*h+2-1=e*h+1 by omega]
      apply Nat.add_right_cancel (m:=e*(h+1))
      calc
        _ = (e*h+1)*e+e := by rw [hT];ring
        _ = _ := by rw [←h₁];ring
    have g := column_array hu w e
    rw [←show y+(h+1)=e*(e*h+2-(h+1)) from hy] at g
    have G := Middle35.marked_layer (by omega : 1≤e*h+2) (hy.trans ht) g
    rw [show h+1+w=h+w+1 by omega] at G
    rw [show (h+1)*(w+1)-(h+1)=(h+1)*w by rw [Nat.mul_succ,Nat.add_sub_cancel]]
    exact G

theorem symmetric_seed (he : 2≤e) (h w : ℕ) :
    ∃ y : ℕ, ((h+w+1)*(e*h+2)-(h+1)*(w+1))*(e*(w+1)) =
      (h+1)*(w+1)*(e*h+2-2)+(h+w+1)*((h+1)*(w+1)+y) ∧
      NatRealized (e*h+2) (h+w+1) (e*(w+1)) ((h+1)*(w+1)) 0 y 0 := by
  obtain ⟨y,g⟩ := symmetric_piece he h w
  have G := g.times (w+1) (Nat.mul_comm _ _).le
  rw [Nat.mul_comm (w+1) e,Nat.mul_comm (w+1) (h+1)] at G
  exact ⟨_,G.finish⟩

#print axioms column_array
#print axioms symmetric_piece
#print axioms symmetric_seed
end RectangularH3.Wide29
