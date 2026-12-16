import FourSelector30
import SkolemBreakArith27
import SteinerUnpadded27

namespace RectangularH3.ShortPencil.Steiner.Directed

theorem prior_cost {a b c r : ℕ} (H : Combined30 a b c r) :
    3*(a*b)≤3*r+a*L a b := by
  rcases H with h|h
  · obtain ⟨_,_,q,_,hqa,hq,_⟩ := gate_iff30.mp h
    exact hq.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hqa) _)
  · unfold Mix30 at h
    dsimp only at h
    obtain ⟨_,_,_,hz,hc,_⟩ := h
    have hl := Nat.mul_le_mul_right (L a b) hz
    omega

theorem diagonal_obstruction {a b c r : ℕ} (ha : 11≤a) (ha3 : a%3=2)
    (hb : b=2*a+1) (hc : c=3*a+4) (he : 3*(a*b)=a*(L a b+c))
    (hr : 3*r=c*a+1) : ¬Combined30 a b c r := by
  have hL : L a b+1=3*a := by unfold L;omega
  have hs : 3*(a*b)+1=3*r+a*L a b := by
    rw [he,hr];ring
  rintro (H|H)
  · obtain ⟨_,_,q,_,hqa,hcost,_,hready⟩ := gate_iff30.mp H
    have eq : q=a := by
      by_contra h
      have m := Nat.mul_le_mul_right (L a b) (show q+1≤a by omega)
      rw [Nat.add_mul,Nat.one_mul] at m
      omega
    subst q
    let p := 2*a/3
    have hp : 2*a=3*p+1 := by unfold p; omega
    have hpL : 2*(a*L a b)=3*(p*L a b)+L a b := by
      rw [←Nat.mul_assoc,hp];ring
    let t := (a+1)/3
    have ht : 3*t=a+1 := by unfold t;omega
    have ht3 : 3≤t-1 := by omega
    have htL : 3*t*L a b=a*L a b+L a b := by rw [ht];ring
    have hloss : L a b + 1 < 3*t*(t-1) := by
      have hh := Nat.mul_le_mul_left (3*t) ht3
      omega
    let x := a-t
    let y := b-t
    have hx : t+x=a := Nat.add_sub_of_le (by omega)
    have hy : t+y=b := Nat.add_sub_of_le (by omega)
    have hkey : 3*(t+x*y)+3*t*L a b = 3*(a*b)+3*t*(t-1) := by
      have eq : L a b=2*(t-1)+x+y := by unfold L;omega
      rw [eq,←hx,←hy]
      have e : t=(t-1)+1 := by omega
      generalize t-1=w at *
      rw [e]
      ring
    have noTail : ¬tailCost a b a≤r := by change ¬t+x*y≤r;omega
    have noPair : ¬2*(a*b)≤2*r+(2*a/3)*L a b := by change ¬2*(a*b)≤2*r+p*L a b;omega
    unfold Ready30 Ready29 at hready
    omega
  · unfold Mix30 at H
    dsimp only at H
    obtain ⟨_,_,_,hz,hc4,_⟩ := H
    have h := Nat.mul_le_mul_right (L a b) hz
    have m := Nat.mul_le_mul_right (L a b) ha
    omega

theorem diagonal_break {a b c : ℕ} (ha : 11≤a) (ha3 : a%3=2)
    (hb : b=2*a+1) (hc : c=3*a+4) : ¬Certified30 a b c := by
  have he : 3*(a*b)=a*(L a b+c) := by
    rw [show L a b+c=3*b by unfold L;omega];ring
  have hr := expected_between_thirds (by omega : 2<a+b) he
  have hm := Nat.mul_mod c a 3
  rw [ha3,show c%3=1 by omega] at hm
  have hsharp : 3*expected a b c=c*a+1 := by omega
  have block (p : ℕ) (hp : a≤p) (hp' : a+p≤c) :
       3*expected a b c+p*L p c<3*(p*c) := by
    have x := (Break.alternate_cost (by omega : 7≤a) hp hp' (by omega : 3*a≤c)
      (show L p c+2=p+c by unfold L;omega) hr.2).2
    exact x
  rintro (H|H|H)
  · exact diagonal_obstruction ha ha3 hb hc he hsharp H
  · exact (not_le_of_gt (block a le_rfl (by omega))) (prior_cost H)
  · exact (not_le_of_gt (block b (by omega) (by omega))) (prior_cost H)

#print axioms diagonal_break
end RectangularH3.ShortPencil.Steiner.Directed
