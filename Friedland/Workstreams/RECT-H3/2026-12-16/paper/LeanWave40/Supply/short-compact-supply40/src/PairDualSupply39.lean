import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import PairMarked39
import PairDualGlue39
import WideTotalArm37
import WideMatrixTail30


/-!
No uniformly chosen parameters for different interpolation problems are
assumed. Each use of join first intersects two polynomial opens on
the very same space. This lower-dimensional price is not rounded on
either exterior strip separately. The exact ceiling supplies the entire
price for the two strips together and for the corners.
-/
namespace RectangularH3.Split26.Pair39.Dual

set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

theorem lift_nat {a b A B m q p z w k : ℕ}
    (ha : A≤a) (hb : B≤b) (hA : m≤A) (hB : m≤B)
    (price : k=z+((A-m)*(b-B)+(B-m)*(a-A)+(a-A)*(b-B))+w)
    (seed : NatRealized A B q p 0 0 z)
    (band : NatRealized m ((a-A)+(b-B)) q 0 0 p w) :
    NatRealized a b q p 0 0 k := by
  have old : Realized (Fin m ⊕ Fin (A-m)) (Fin m ⊕ Fin (B-m)) (Fin q)
      (Fin p) Nil Nil (Fin z) := by
    apply by_card seed
    all_goals simp only [Nil,Fintype.card_sum,Fintype.card_fin]
    all_goals omega
  have side : Realized (Fin m) (Fin (a-A) ⊕ Fin (b-B)) (Fin q)
      Nil Nil (Fin p) (Fin w) := by
    apply by_card band
    all_goals simp only [Nil,Fintype.card_sum,Fintype.card_fin]
  refine realized_relabel (Fintype.equivFinOfCardEq ?_).symm
    (Fintype.equivFinOfCardEq ?_).symm (.refl _) (.refl _) (.refl _) (.refl _)
    (Fintype.equivFinOfCardEq ?_).symm (join old side)
  all_goals simp only [Ax,Tot,Cap,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  all_goals try rw [Nat.mul_comm (a-A) (B-m)]
  all_goals omega

#print axioms lift_nat
end RectangularH3.Split26.Pair39.Dual


/-!
A paid mixed-width packet, including nonperfect seeds. No relation
between R and c is necessary here; R is the total number of labels in
the enclosing problem. Supply only the numerical surplus of the seed,
instead of any exact-ratio identity. A positive unused seed surplus is
charged in full, never rounded down.
-/
namespace RectangularH3.Split26.Pair39.Dual
variable {a b A B q p z R : ℕ}

set_option maxHeartbeats 3000000

theorem extend_piece (hA : 3≤A) (hB : 3≤B) (ha : A≤a) (hb : B≤b) (hq : 0<q)
    (hp : q≤p) (h₁ : q+p≤A*q) (h₂ : q+p≤B*q)
    (seed : NatRealized A B q p 0 0 z)
    (hvol : a*b*q + p*(A+B-2) + q*(p+z) ≤ p*(a+b-2) + q*R + A*B*q) :
    p≤R ∧ Wide29.Piece a q b R p := by
  let m := min A B
  let D := (a-A)+(b-B)
  let U := (A-m)*(b-B)+(B-m)*(a-A)+(a-A)*(b-B)
  have hm : q+p≤m*q := by
    rcases le_total A B with h|h
    · dsimp only [m];rw [min_eq_left h];exact h₁
    · dsimp only [m];rw [min_eq_right h];exact h₂
  have hab : a*b=A*B+(m*D+U) := by
    have hx : A+(a-A)=a := by omega
    have hy : B+(b-B)=b := by omega
    have hu : A=(A-m)+m := by dsimp [m];omega
    have hv : B=(B-m)+m := by dsimp [m];omega
    calc
      a*b = (A+(a-A))*(B+(b-B)) := by rw [hx,hy]
      _ = A*B+(A*(b-B)+B*(a-A)+(a-A)*(b-B)) := by ring
      _ = _ := by
        rw [congrArg (· * (b-B)) hu,congrArg (· * (a-A)) hv]
        dsimp only [U,D]
        ring
  have ht : a+b-2=A+B-2+D := by dsimp [D];omega
  have he : a*b*q + p*(A+B-2) + q*(p+z) =
      (A*B*q+p*(A+B-2)) + (m*D*q+q*(p+z+U)) := by
    rw [hab];ring
  have hh : p*(a+b-2) + q*R + A*B*q =
      (A*B*q+p*(A+B-2)) + (D*p+q*R) := by
    rw [ht];ring
  rw [he,hh] at hvol
  have hv : m*D*q+q*(p+z+U) ≤ D*p+q*R := Nat.le_of_add_le_add_left hvol
  have hl : q*D+D*p≤m*D*q := by
    calc
      _ = (q+p)*D := by ring
      _ ≤ m*q*D := Nat.mul_le_mul_right _ hm
      _ = _ := by ring
  have cover : p+z+U+D≤R := by
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [Nat.mul_add q (p+z+U)]
    omega
  let w := R-(p+z+U)
  have price : R=p+z+U+w := by dsimp [w];omega
  have hw : D≤w := by omega
  have cap : m*D*q≤D*p+q*w := by
    rw [price,Nat.mul_add q (p+z+U)] at hv
    omega
  have band : NatRealized m D q 0 0 p w := by
    by_cases hd : D=0
    · rw [hd]
      exact realized_bc (Wide29.emptyC m q 0 0 w p)
    exact Wide29.Poles.total_arm (by dsimp [m];omega) (by omega) hw hp cap
  refine ⟨by omega,?_⟩
  unfold Wide29.Piece
  apply realized_bc
  have kk : R-p=z+U+w := by omega
  exact lift_nat (m:=m) (k:=R-p) ha hb (Nat.min_le_left _ _) (Nat.min_le_right _ _) kk seed band

theorem perfect_piece (hA : 3≤A) (hB : 3≤B) (ha : A≤a) (hb : B≤b) (hq : 0<q)
    (hp : q≤p) (h₁ : q+p≤A*q) (h₂ : q+p≤B*q)
    (hz : A*B*q=p*(A+B-2)+q*(p+z))
    (seed : NatRealized A B q p 0 0 z) (vol : a*b*q ≤ p*(a+b-2) + q*R) :
    Wide29.Piece a q b R p := by
  refine (extend_piece (R:=R) hA hB ha hb hq hp h₁ h₂ seed ?_).2
  rw [hz]
  omega

#print axioms extend_piece
#print axioms perfect_piece
end RectangularH3.Split26.Pair39.Dual
