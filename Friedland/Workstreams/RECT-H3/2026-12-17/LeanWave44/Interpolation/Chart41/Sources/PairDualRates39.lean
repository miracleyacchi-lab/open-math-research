import PairDualSupply39
import Early34Mosaic
import MidSpareCritical
import WideInteger37


/-!
Transport to the literal integer grid. Packet orientation is q along
the final third axis. All adjacent packets share R, so the outside-arm
budget cannot be spent a second time.
-/
namespace RectangularH3.Split26.Pair39.Dual
open Middle34
variable {a b A B q p z R c d u n : ℕ}

theorem inserts (hA : 3≤A) (hB : 3≤B) (ha : A≤a) (hb : B≤b) (hq : 0<q)
    (hp : q≤p) (h₁ : q+p≤A*q) (h₂ : q+p≤B*q)
    (seed : NatRealized A B q p 0 0 z)
    (hvol : a*b*q + p*(A+B-2) + q*(p+z) ≤ p*(a+b-2) + q*R + A*B*q)
    (base : Fits a b R d u) (width : c=d+q*n) (owners : u+p*n≤R) :
    GridSpan a b c R := by
  have t : Fits a b R q p := fun _ => (extend_piece hA hB ha hb hq hp h₁ h₂ seed hvol).2
  rw [width]
  exact (base.add (t.copies n)).grid owners

theorem exact_width (hs : Strict a b c) (hq : 0<q) (hc : q ∣ c)
    (hr : q*expected a b c=p*c) :
    ∃ n, c=q*n ∧ expected a b c=p*n ∧ a*b*q≤p*(a+b-2)+q*expected a b c := by
  obtain ⟨n,hn⟩ := hc
  have hR : expected a b c=p*n := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [hr,hn];ring
  have ha := hs.first
  have hb := hs.ordered₂
  have hD : a+b+c-2=a+b-2+c := by omega
  refine ⟨n,hn,hR,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0<c by omega)
  calc
    a*b*q*c = a*b*c*q := by ring
    _ ≤ (a+b+c-2)*expected a b c*q :=
      Nat.mul_le_mul_right _ (Packet.Multi.Spare.ceiling_bounds hs).2.2.1
    _ = _ := by
      rw [hD,Nat.mul_assoc (a+b-2+c) (expected a b c) q,
        Nat.mul_comm (expected a b c) q,hr]
      ring

theorem exact_grid (hs : Strict a b c)
    (hA : 3≤A) (hB : 3≤B) (ha : A≤a) (hb : B≤b) (hq : 0<q)
    (hp : q≤p) (h₁ : q+p≤A*q) (h₂ : q+p≤B*q)
    (hz : A*B*q=p*(A+B-2)+q*(p+z))
    (seed : NatRealized A B q p 0 0 z)
    (hc : q ∣ c) (hr : q*expected a b c=p*c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨m,hw,hR,hvol⟩ := exact_width hs hq hc hr
  have t : Fits a b (expected a b c) q p :=
    fun _ => perfect_piece hA hB ha hb hq hp h₁ h₂ hz seed hvol
  have hp' : p*m≤expected a b c := hR.ge
  exact (congrArg (fun k => GridSpan a b k (expected a b c)) hw).mpr ((t.copies m).grid hp')

#print axioms inserts
#print axioms exact_width
#print axioms exact_grid
end RectangularH3.Split26.Pair39.Dual


/-! Perfect integer cores transported at a nonintegral global slope.
The parity alternative follows from balance itself; it is not supplied
as an extra assumption.  In particular the family A=2t, B=q−2t+2
is valid for every q>2t, with neither a parity condition nor coprimality.
-/
namespace RectangularH3.Split26.Pair39.Dual
variable {a b c A B q t R : ℕ}
set_option maxHeartbeats 1800000

theorem balanced_integer (ht : 2≤t) (hA : 2*t≤A) (hB : 3≤B) (hq : 2*t≤q)
    (bal : (A-t)*q=t*(A-2)+t*B) :
    q≤t*B ∧ q+t*B≤A*q ∧ q+t*B≤B*q ∧
    A*B*q=t*B*(A+B-2)+q*(t*B+0) ∧
    NatRealized A B q (t*B) 0 0 0 := by
  have hq' : q≤t*B := by
    have he : t*(A-2) ≤ (A-t-1)*q := by
      calc
        _ ≤ t*(A-2+(A-2*t)) := Nat.mul_le_mul_left _ (by omega)
        _ = (A-t-1)*(2*t) := by rw [show A-2+(A-2*t)=2*(A-t-1) by omega];ring
        _ ≤ _ := Nat.mul_le_mul_left _ hq
    have hj : (A-t-1)*q+q=(A-t)*q := by
      rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    omega
  have h₁ : q+t*B≤A*q := by
    have hl : q≤t*q := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right q (show 1≤t by omega)
    have he : (A-t)*q+t*q=A*q := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    omega
  have h₂ : q+t*B≤B*q := by
    calc
      _ ≤ (q-t)*B+t*B := by
        have he : q≤(q-t)*B := by
          have h := Nat.mul_le_mul_left (q-t) (show 2≤B by omega)
          omega
        omega
      _ = _ := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega),Nat.mul_comm]
  have hz : A*B*q=t*B*(A+B-2)+q*(t*B+0) := by
    have he : A*q=t*(A-2)+t*B+t*q := by
      rw [←bal,←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    calc
      A*B*q=A*q*B := by ring
      _ = _ := by rw [he,show A+B-2=A-2+B by omega];ring
  have ho : B%2=0 ∨ 2*t<A ∨ 2*t<q := by
    by_contra h
    have ze : A=2*t := by omega
    have zq : q=2*t := by omega
    have hc : t*(2*t)=t*(2*t-2+B) := by
      rw [Nat.mul_add t (2*t-2)]
      rw [ze,zq,show 2*t-t=t by omega] at bal
      exact bal
    have := Nat.eq_of_mul_eq_mul_left (show 0<t by omega) hc
    omega
  have u := Wide29.IntegerPane.paid (T:=t*B) ht hA hq (by omega) ho le_rfl bal.le
  exact ⟨hq',h₁,h₂,hz,u.close le_rfl⟩

theorem balanced_piece (ht : 2≤t) (hA : 2*t≤A) (hB : 3≤B) (hq : 2*t≤q)
    (bal : (A-t)*q=t*(A-2)+t*B) (ha : A≤a) (hb : B≤b)
    (vol : a*b*q ≤ (t*B)*(a+b-2)+q*R) :
    Wide29.Piece a q b R (t*B) := by
  obtain ⟨hp,h₁,h₂,hz,seed⟩ := balanced_integer ht hA hB hq bal
  exact perfect_piece (by omega) hB ha hb (by omega) hp h₁ h₂ hz seed vol

theorem balanced_grid (hs : Strict a b c)
    (ht : 2≤t) (hA : 2*t≤A) (hB : 3≤B) (hq : 2*t≤q)
    (bal : (A-t)*q=t*(A-2)+t*B) (ha : A≤a) (hb : B≤b)
    (hc : q ∣ c) (hr : q*expected a b c=(t*B)*c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨hp,h₁,h₂,hz,seed⟩ := balanced_integer ht hA hB hq bal
  exact exact_grid hs (by omega) hB ha hb (by omega) hp h₁ h₂ hz seed hc hr

theorem free_slope (hs : Strict a b c)
    (ht : 2≤t) (hq : 2*t<q) (ha : 2*t≤a) (hb : q-2*t+2≤b)
    (hc : q ∣ c) (hr : q*expected a b c=t*(q-2*t+2)*c) :
    GridSpan a b c (expected a b c) := by
  refine balanced_grid hs ht le_rfl (by omega) hq.le ?_ ha hb hc hr
  rw [show 2*t-t=t by omega,←Nat.mul_add,show 2*t-2+(q-2*t+2)=q by omega]

theorem grid_13_54_442 : GridSpan 13 54 442 612 := by
  exact free_slope (a:=13) (b:=54) (c:=442) (q:=13) (t:=6)
    ⟨by decide,by decide,by decide,by decide⟩ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

#print axioms balanced_integer
#print axioms balanced_piece
#print axioms balanced_grid
#print axioms free_slope
#print axioms grid_13_54_442
end RectangularH3.Split26.Pair39.Dual
