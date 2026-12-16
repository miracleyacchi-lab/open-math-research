import PairDualRates39


/-! Integer width intervals with a fixed owner discount. Concatenation
uses a common ambient rank, so each label's foreign arms are supplied by
true owners of the other blocks. No finite tabulation or congruence is
required on total width. -/
namespace RectangularH3.Split26.Pair39.Dual
open Middle34
variable {a b c R j D L U D' L' U' n q p : ℕ}

structure Interval (a b R j D L U : ℕ) : Prop where
  ordered : L≤U
  emit : ∀ c, L≤c → c≤U → ∃ r, r+D=j*c ∧ Fits a b R c r

theorem Interval.add (A : Interval a b R j D L U)
    (B : Interval a b R j D' L' U') :
    Interval a b R j (D+D') (L+L') (U+U') := by
  refine ⟨Nat.add_le_add A.ordered B.ordered,?_⟩
  intro c hl hu
  let x := min U (c-L')
  have h₁ := A.ordered
  have h₂ := B.ordered
  obtain ⟨r,hr,gr⟩ := A.emit x (by unfold x;omega) (min_le_left ..)
  obtain ⟨s,hs,gs⟩ := B.emit (c-x) (by unfold x;omega) (by unfold x;omega)
  have he : x+(c-x)=c := Nat.add_sub_of_le (by unfold x;omega)
  refine ⟨r+s,?_,?_⟩
  · have h : j*x+j*(c-x)=j*c := by rw [←Nat.mul_add,he]
    omega
  have g := gr.add gs
  rwa [he] at g

theorem Interval.copies (A : Interval a b R j D L U) (n : ℕ) :
    Interval a b R j (D*n) (L*n) (U*n) := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero]
    refine ⟨le_rfl,?_⟩
    intro c _ hu
    have hc : c=0 := by omega
    subst c
    exact ⟨0,by simp,Fits.empty a b R⟩
  | succ n ih => rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ];exact ih.add A

theorem Interval.grid (A : Interval a b R j D L U) (hl : L≤c) (hu : c≤U)
    (budget : j*c≤R+D) : GridSpan a b c R := by
  obtain ⟨r,hr,g⟩ := A.emit c hl hu
  exact g.grid (by omega)

theorem paid_from_left (hL : 0<L) (hq : L≤q) (hp : p+D=j*q)
    (cost : a*b*L+D*(a+b-2)≤j*L*(a+b-2)+L*R) :
    a*b*q≤p*(a+b-2)+q*R := by
  have h : a*b≤j*(a+b-2)+R := by
    apply Nat.le_of_mul_le_mul_right _ hL
    exact ((Nat.le_add_right (a*b*L) (D*(a+b-2))).trans cost).trans_eq (by ring)
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hq
  apply Nat.le_of_add_le_add_right (b:=D*(a+b-2))
  calc
    _ = (a*b*L+D*(a+b-2))+a*b*u := by rw [hu];ring
    _ ≤ (j*L*(a+b-2)+L*R)+(j*(a+b-2)+R)*u :=
      Nat.add_le_add cost (Nat.mul_le_mul_right _ h)
    _ = j*q*(a+b-2)+q*R := by rw [hu];ring
    _ = _ := by rw [←hp];ring

#print axioms Interval.add
#print axioms Interval.copies
#print axioms Interval.grid
#print axioms paid_from_left
end RectangularH3.Split26.Pair39.Dual


/-! Two unconditional discount schedules. The smaller discount uses a
rectangular matrix seed and the larger one a closed integral pane. No
hypothesis concerns a chart, transfer graph or generic configuration. -/
namespace RectangularH3.Split26.Pair39.Dual
open Middle34
variable {a b c R j D L U L' U' n r q : ℕ}
set_option maxHeartbeats 2200000

theorem single_interval (hj : 2≤j) (ha : j+1≤a)
    (hl : 2≤L) (hu : L≤U) (hb : j*(U-1)+1≤b)
    (cost : a*b*L+(j-1)*(a+b-2)≤j*L*(a+b-2)+L*R) :
    Interval a b R j (j-1) L U := by
  refine ⟨hu,?_⟩
  intro q hq hq'
  let p := j*(q-1)+1
  have hp : p+(j-1)=j*q := by
    have h : j*(q-1)+j=j*q := by rw [←Nat.mul_succ,Nat.succ_eq_add_one,show q-1+1=q by omega]
    unfold p
    omega
  have hp₁ : q≤p := by
    have h := Nat.mul_le_mul_right (q-1) hj
    unfold p;omega
  have hp₂ : 3≤p := by
    have h := Nat.mul_le_mul_left j (show 1≤q-1 by omega)
    rw [Nat.mul_one] at h
    unfold p;omega
  have hp₃ : p≤b := (Nat.add_le_add_right (Nat.mul_le_mul_left j
    (Nat.sub_le_sub_right hq' 1)) _).trans hb
  have h₁ : q+p≤(j+1)*q := by rw [Nat.add_mul,Nat.one_mul];omega
  have h₂ : q+p≤p*q := by
    have h := Nat.mul_le_mul_left p (show 2≤q by omega)
    omega
  have hz : (j+1)*p*q=p*(j+1+p-2)+q*(p+0) := by
    rw [show j+1+p-2=j*q by omega];ring
  have G := (Wide29.Piece.matrix (a:=j+1) (c:=q) (R:=p) (t:=1)
    (by omega) (by rw [Nat.add_sub_cancel];unfold p;omega)).copies p (by simp)
  have seed : NatRealized (j+1) p q p 0 0 0 := G.close (by simp)
  refine ⟨p,hp,fun _ => ?_⟩
  exact perfect_piece (by omega) hp₂ ha hp₃ (by omega) hp₁ h₁ h₂ hz seed
    (paid_from_left (by omega) hq hp cost)

theorem large_interval (hj : 2≤j) (ha : 2*j≤a)
    (hl : 2*j<L) (hu : L≤U) (hb : U-2*j+2≤b)
    (cost : a*b*L+j*(2*j-2)*(a+b-2)≤j*L*(a+b-2)+L*R) :
    Interval a b R j (j*(2*j-2)) L U := by
  refine ⟨hu,?_⟩
  intro q hq hq'
  let B := q-2*j+2
  have hB : B+(2*j-2)=q := by unfold B;omega
  have hp : j*B+j*(2*j-2)=j*q := by rw [←Nat.mul_add,hB]
  have bal : (2*j-j)*q=j*(2*j-2)+j*B := by
    rw [show 2*j-j=j by omega,Nat.add_comm (j*(2*j-2)),hp]
  exact ⟨j*B,hp,fun _ => balanced_piece hj le_rfl (by unfold B;omega)
    (by omega) bal ha (by unfold B;omega) (paid_from_left (by omega) hq hp cost)⟩

theorem mixed_grid (hj : 2≤j) (ha : 2*j≤a)
    (hl : 2≤L) (hu : L≤U) (hb : j*(U-1)+1≤b)
    (hl' : 2*j<L') (hu' : L'≤U') (hb' : U'-2*j+2≤b)
    (cost : a*b*L+(j-1)*(a+b-2)≤j*L*(a+b-2)+L*R)
    (cost' : a*b*L'+j*(2*j-2)*(a+b-2)≤j*L'*(a+b-2)+L'*R)
    (lo : L*n+L'*r≤c) (hi : c≤U*n+U'*r)
    (bill : j*c≤R+((j-1)*n+j*(2*j-2)*r)) :
    GridSpan a b c R := by
  have X := single_interval hj (by omega) hl hu hb cost
  have Y := large_interval hj ha hl' hu' hb' cost'
  exact ((X.copies n).add (Y.copies r)).grid lo hi bill

#print axioms single_interval
#print axioms large_interval
#print axioms mixed_grid
end RectangularH3.Split26.Pair39.Dual
