import PairFamilyReal39
import PairDualSupply39
import SplitGridBridge26

/-! Standalone direct-discount application.  The two numerical lemmas
below have identical proof bodies to their wider price-chart versions.
The flexible aggregate works directly with Piece; it needs no scaled
panes, atlas registrations or finite lists of small-axis templates. -/
namespace RectangularH3.Split26.Pair39.Discount.Light41
open scoped Nat
variable {a b q c R n j P Q : ℕ}
set_option maxHeartbeats 2100000

theorem ticket (hj : 2≤j) (hq : 6≤q) :
    3≤j*(q-1)+1 ∧ q≤j*(q-1) ∧ q+j*(q-1)≤(j+1)*q ∧
    q+j*(q-1)≤(j*(q-1)+1)*q ∧
    (j+1)*(j*(q-1)+1)*q=j*(q-1)*(j+1+(j*(q-1)+1)-2)+q*(j*(q-1)+(j+1)) := by
  have h : j*(q-1)+j=j*q := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,show q-1+1=q by omega]
  have h₁ : j≤j*(q-1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left j (show 1≤q-1 by omega)
  have h₂ := Nat.mul_le_mul_right (q-1) hj
  have h₃ : q+j*(q-1)≤(j+1)*q := by rw [Nat.add_mul,Nat.one_mul]; omega
  refine ⟨by omega,by omega,h₃,h₃.trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
  rw [show j+1+(j*(q-1)+1)-2=j*q by omega]
  ring

theorem packet (hj : 2≤j) (hq : 6≤q) (ha : j+1≤a) (hb : j*(q-1)+1≤b)
    (vol : a*b*q≤j*(q-1)*(a+b-2)+q*R) :
    Wide29.Piece a q b R (j*(q-1)) := by
  obtain ⟨hB,hp,h₁,h₂,hz⟩ := ticket hj hq
  exact Dual.perfect_piece (by omega) hB ha hb (by omega)
    hp h₁ h₂ hz (All.seed hj hq) vol

theorem monotone_price (hp : 0<P) (h : P≤q)
    (vol : a*b*P≤j*(P-1)*(a+b-2)+P*R) :
    a*b*q≤j*(q-1)*(a+b-2)+q*R := by
  have hq : (q-1)*P+P=q*P := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have hP : (P-1)*q+q=P*q := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have hineq : (P-1)*q≤(q-1)*P := by rw [Nat.mul_comm P q] at hP;omega
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = a*b*P*q := by ring
    _ ≤ (j*(P-1)*(a+b-2)+P*R)*q := Nat.mul_le_mul_right _ vol
    _ = j*(a+b-2)*((P-1)*q)+P*R*q := by ring
    _ ≤ j*(a+b-2)*((q-1)*P)+P*R*q :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hineq) _
    _ = _ := by ring

theorem aggregate (hj : 2≤j) (ha : j+1≤a) (hp : 6≤P)
    (ho : P≤Q) (hb : j*(Q-1)+1≤b) (vol : a*b*P≤j*(P-1)*(a+b-2)+P*R)
    (hl : P*n≤c) (hu : c≤Q*n) (budget : j*(c-n)≤R) :
    Wide29.Piece a c b R (j*(c-n)) := by
  induction n generalizing c with
  | zero =>
    rw [Nat.mul_zero] at hu
    have he : c=0 := by omega
    rw [he,Nat.sub_zero,Nat.mul_zero]
    exact realized_bc (Wide29.emptyC ..)
  | succ n ih =>
    rw [Nat.mul_succ] at hl hu
    let x := min Q (c-P*n)
    have hx : P≤x := by unfold x;omega
    have hy : x≤Q := min_le_left ..
    have u : P*n≤c-x := by unfold x;omega
    have scaled := Nat.mul_le_mul_right n ho
    have v : c-x≤Q*n := by unfold x;omega
    have hn : n≤c-x := by
      have hh := Nat.mul_le_mul_right n (show 1≤P by omega)
      rw [Nat.one_mul] at hh
      omega
    have hw : c-x+x=c := by unfold x;omega
    have he : j*(c-x-n)+j*(x-1)=j*(c-(n+1)) := by
      rw [←Nat.mul_add,show c-x-n+(x-1)=c-(n+1) by omega]
    change j*(c-(n+1))≤R at budget
    rw [←he] at budget
    have hb' := Nat.mul_le_mul_left j (Nat.sub_le_sub_right hy 1)
    have z := packet hj (show 6≤x by omega) ha (by omega)
      (monotone_price (by omega) hx vol)
    have y := (ih u v (by omega)).add z budget
    rw [hw,he] at y
    exact y

theorem interval_grid (hj : 2≤j) (ha : j+1≤a) (hp : 6≤P)
    (ho : P≤Q) (hb : j*(Q-1)+1≤b) (vol : a*b*P≤j*(P-1)*(a+b-2)+P*R)
    (hl : P*n≤c) (hu : c≤Q*n) (budget : j*(c-n)≤R) :
    GridSpan a b c R := by
  have g := aggregate hj ha hp ho hb vol hl hu budget
  exact grid_of_realized (realized_bc (g.close budget))

theorem full_grid (hs : Strict a b c)
    (hj : 2≤j) (hq : 6≤q) (ha : j+1≤a) (hb : j*(q-1)+1≤b)
    (hc : q ∣ c) (hr : q*expected a b c=j*(q-1)*c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨n,hn⟩ := hc
  have hx := hs.first
  have hy := hs.ordered₂
  have hD : a+b+c-2=a+b-2+c := by omega
  have hR : expected a b c=j*(q-1)*n := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<q by omega)
    rw [hr,hn];ring
  have bl : j*(c-n)=expected a b c := by
    have h : (q-1)*n+n=q*n := by
      rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    rw [hR,show c-n=(q-1)*n by omega,Nat.mul_assoc]
  refine interval_grid hj ha hq le_rfl hb ?_ hn.ge hn.le bl.le
  have ce : a*b*c≤(a+b+c-2)*expected a b c :=
    (_root_.ceilDiv_le_iff_le_mul (show 0<a+b+c-2 by omega)).mp
      (show a*b*c ⌈/⌉ (a+b+c-2) ≤ expected a b c from le_rfl)
  apply Nat.le_of_mul_le_mul_right _ (show 0<c by omega)
  calc
    a*b*q*c = a*b*c*q := by ring
    _ ≤ (a+b+c-2)*expected a b c*q := Nat.mul_le_mul_right _ ce
    _ = _ := by
      rw [hD,Nat.mul_assoc (a+b-2+c) (expected a b c) q,
        Nat.mul_comm (expected a b c) q,hr]
      ring

#print axioms packet
#print axioms monotone_price
#print axioms aggregate
#print axioms interval_grid
#print axioms full_grid
end RectangularH3.Split26.Pair39.Discount.Light41
