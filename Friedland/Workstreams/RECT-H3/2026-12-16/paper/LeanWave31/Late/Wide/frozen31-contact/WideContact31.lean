import WidePureTail31
import WideDensity29
import MidSpareCritical

/-! Unbounded contact construction. No range table is imported or required. -/
namespace RectangularH3.Wide29
open Split26

variable {a b c q p D m n k R : ℕ}

/-- One owner per C coordinate, with the complementary marks paying
for the precise missing matrix rectangle. -/
theorem matrix_frame (ha : 1≤a) (hr : 1+(a-1)*(b-1)≤R) :
    NatRealized a b R R 0 0 0 := by
  have h : Piece a 1 b R 1 := Piece.matrix ha hr
  have g := (h.copies R (by rw [Nat.one_mul])).close (by rw [Nat.one_mul])
  exact realized_bc g

/-- The block is an actual tangent construction; its last c−pm
coordinates are paid solely by complementary full labels. -/
theorem contact_grid (ha : 1≤a) (hq : q=2 ∨ q=3)
    (hd : D+p=q*a) (hD : q<D) (hp : q<p) (hm : p%q≠0)
    (hb : b=q*(m*n)) (h₀ : 1+(a-1)*(q*m-1) ≤ p*m)
    (hr : p*(m*n)≤R) (h₂ : D*(c-p*m)≤q*(R-p*m)) :
    GridSpan a b c R := by
  have H := matrix_frame ha h₀
  have G := pure_cross (pure_tail hq hd hD hp hm h₂) m
  have B : Block a (p*m+(c-p*m)) q p R m := by
    have K := realized_nat_split a (q*m) (p*m) (c-p*m) (p*m) 0 0 0 0 (R-p*m) 0
      H (by rw [Nat.zero_add]; exact G)
    simpa only [Block,Nat.add_zero,Nat.zero_add] using K
  have P : Piece a b (p*m+(c-p*m)) R (p*(m*n)) := by
    rw [hb]
    exact block_repeat B n hr
  have htop : c≤p*m+(c-p*m) := by omega
  exact grid_of_complex (span_project_last htop (complex_of_grid
    (grid_of_realized (P.close hr))))

theorem contact_shape (ha : 2≤a) (hq : 0<q) (hm : 0<m)
    (hd : D+p=q*a) (he : D*m=q*m+(a-2)) :
    1+(a-1)*(q*m-1)=p*m ∧ D*(p*m)=p*(a-2)+q*(p*m) := by
  have hQ : 1≤q*m := Nat.mul_pos hq hm
  have hA : (a-1)*(q*m-1)+(a-1)+q*m=a*(q*m) := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hQ,
      ←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1≤a by omega)]
  have hP : D*m+p*m=a*(q*m) := by rw [← Nat.add_mul,hd]; ring
  refine ⟨by omega,?_⟩
  rw [Nat.mul_left_comm,he]; ring

/-- A rank-density ray with no upper bound on any axis. The contact
identity Dm = qm + a − 2 pays the pure tail exactly, including rounding.
The construction does not invoke a finite roster or a seed premise. -/
theorem universal_contact (H : Strict a b c) (hq : q=2 ∨ q=3)
    (hd : D+p=q*a) (hD : q<D) (hp : q<p) (hm : p%q≠0)
    (he : D*m=q*m+(a-2)) (hb : b=q*(m*n))
    (hr : expected a b c=p*(m*n)) : SpanAt a b c := by
  have ha := H.first
  have hab := H.ordered₁
  have hv := (Packet.Multi.Spare.ceiling_bounds H).2.2.1
  have hm' : 0<m := by
    by_contra! h
    rw [show m=0 by omega,Nat.mul_zero,Nat.mul_zero] at he
    omega
  have hn : 0<n := by
    by_contra! h
    rw [hb,show n=0 by omega,Nat.mul_zero,Nat.mul_zero] at hab
    omega
  have hg : p*m≤expected a b c := by
    rw [hr,← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ hn
  obtain ⟨h₀,h₁⟩ := contact_shape (by omega) (by omega) hm' hd he
  apply complex_of_grid
  apply contact_grid (by omega) hq hd hD hp hm hb h₀.le hr.ge
  rw [hr,show a+b+c-2=a+b-2+c by omega,hb] at hv
  have hT := upper_ratio (Nat.mul_pos hm' hn) hd hv
  have hU : D*c≤p*(a-2)+q*expected a b c := by
    rw [hr]
    rw [show a+q*(m*n)-2=a-2+q*(m*n) by omega] at hT
    exact hT.trans_eq (by ring)
  have hg' := Nat.mul_le_mul_left q hg
  rw [Nat.mul_sub,Nat.mul_sub,h₁]
  omega

/-- In particular, the small-deficit rays 2E=3b and 3E=4b, at widths
divisible by q(a−2), including the full outer and large-first ranges
subject only to these stated arithmetic restrictions. -/
theorem contact_small_deficit (H : Strict a b c) (hq : q=2 ∨ q=3)
    (hb : q*(a-2)∣b) (he : q*deficit a b c=(q+1)*b) :
    SpanAt a b c := by
  have ha := H.first
  have ht := (Packet.Multi.Spare.ceiling_bounds H).2.1
  let p := q*a-(q+1)
  have hd : (q+1)+p=q*a := by
    unfold p; rcases hq with rfl|rfl <;> omega
  obtain ⟨n,hn⟩ := hb
  rw [Nat.mul_assoc] at hn
  have H₁ : (q+1)*(a-2)=q*(a-2)+(a-2) := by ring
  apply universal_contact H hq hd (by omega) (by rcases hq with rfl|rfl <;> omega)
    (by rcases hq with rfl|rfl <;> omega) H₁ hn
  apply Nat.eq_of_mul_eq_mul_left (show 0<q by omega)
  have hx : deficit a b c + expected a b c = a*b := by unfold deficit; omega
  have h := congrArg (q * ·) hx
  rw [Nat.mul_add,he] at h
  have hj : q*(a*b)=(q+1)*b+q*(p*((a-2)*n)) := by
    calc
      _ = (q*a)*b := by ring
      _ = ((q+1)+p)*b := by rw [hd]
      _ = _ := by rw [Nat.add_mul,hn]; ring
  omega

#print axioms matrix_frame
#print axioms contact_grid
#print axioms universal_contact
#print axioms contact_small_deficit
end RectangularH3.Wide29
