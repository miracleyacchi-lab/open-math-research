import Early37RibbonCell

/-!
A two-strip exact budget at E=b+2(a-2). One width can be taken
divisible by d=a-2; the other absorbs the rounding of the local
excess. Neither b nor the total height c need be even.
-/
namespace RectangularH3.Middle37.Double
open Split26 Wide29 Middle34
variable {a b c Q s d m w v j n R : ℕ}

def Y (d w : ℕ) : ℕ := (d+1)*(w-1)+1

theorem fee (hw : 1≤w) : Y d w+d=(d+1)*w := by
  unfold Y
  have h := congrArg ((d+1)*·) (Nat.sub_add_cancel hw)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

theorem transverse (hw : 1≤w) (hs : s≤d) (hc : d*m≤s*w) :
    NatRealized (d+2) m w 0 0 (Y d w) (m+s) := by
  by_cases hm : m=0
  · subst m;exact realized_bc (emptyC ..)
  let D := (d+1)*m-s
  have h : s≤(d+1)*m :=
    (show s≤d+1 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hd : D+s=(d+1)*m := Nat.sub_add_cancel h
  have h₁ : D+(m+s)=(d+2)*m := by
    calc
      _ = (d+1)*m+m := by omega
      _ = _ := by ring
  have h₂ : D*w+s*w=m*Y d w+d*m := by
    calc
      _ = (D+s)*w := by ring
      _ = m*((d+1)*w) := by rw [hd];ring
      _ = _ := by rw [←fee hw];ring
  exact Poles.excess_band (by omega) (by omega) h₁ (by omega)

theorem slab (hw : 1≤w) (hy : Q+d≤(d+1)*w)
    (hs : s≤d) (hm : m≤Q) (hc : d*m≤s*w) :
    NatRealized (d+2) Q w (Q-m) 0 (Y d w-(Q-m)) (m+s) := by
  have ht := fee (d:=d) hw
  have hY : Y d w-(Q-m)+(Q-m)=Y d w := Nat.sub_add_cancel (by omega)
  have G := Middle35.marked_layer (a:=d+2) (m:=m) (w:=w) (r:=Q-m)
    (y:=Y d w-(Q-m)) (z:=m+s) (by omega)
    (by rw [hY,show d+2-1=d+1 by omega];rfl)
    (by rw [hY];exact transverse hw hs hc)
  rwa [Nat.sub_add_cancel hm] at G

theorem two (hR : R+2*d=(d+1)*b)
    (hw : 1≤w) (hv : 1≤v) (hb : w+v=b)
    (hY : Q+d≤(d+1)*w) (hZ : Q+d≤(d+1)*v)
    (hs : s≤d) (ht : m+n+s=Q) (hm : d*m≤s*w) (hn : d*n≤s*v) :
    Fits (d+2) b R Q (Q+s) := by
  intro _
  have f := slab hw hY hs (by omega) hm
  have g := slab hv hZ hs (by omega) hn
  have h₁ := fee (d:=d) hw
  have h₂ := fee (d:=d) hv
  have hh : R+2*d=(d+1)*w+(d+1)*v := by rw [←Nat.mul_add,hb,hR]
  have J := realized_nat_split (d+2) Q w v (Q-m) (Q-n) 0 0
    (Y d w-(Q-m)) (Y d v-(Q-n)) 0
    (by rw [show 0+(Q-n)=m+s by omega];exact f)
    (by rw [show 0+(Q-m)=n+s by omega];exact g)
  rw [hb,show (Q-m)+(Q-n)=Q+s by omega,
    show (Y d w-(Q-m))+(Y d v-(Q-n))=R-(Q+s) by omega] at J
  exact J

theorem multiple (hR : R+2*d=(d+1)*b)
    (hw : 1≤d*j) (hv : 1≤v) (hb : d*j+v=b)
    (hY : Q+d≤(d+1)*(d*j)) (hZ : Q+d≤(d+1)*v)
    (hs : s≤d) (hs' : s≤Q) (hc : Q*d≤s*(b+d)) :
    Fits (d+2) b R Q (Q+s) := by
  let m := min (Q-s) (s*j)
  let n := Q-s-m
  have h₁ : m≤Q-s := min_le_left _ _
  have h₂ : m≤s*j := min_le_right _ _
  refine two (m:=m) (n:=n) hR hw hv hb hY hZ hs (by unfold n;omega) ?_ ?_
  · exact (Nat.mul_le_mul_left d h₂).trans_eq (by ring)
  by_cases h : Q-s≤s*j
  · have hm : m=Q-s := min_eq_left h
    rw [show n=0 by unfold n;omega,Nat.mul_zero];omega
  have hm : m=s*j := min_eq_right (by omega)
  have hz : n+s*j+s=Q := by unfold n;omega
  have H : d*n+(s*(d*j)+s*d)≤s*v+(s*(d*j)+s*d) := by
    calc
      _ = (n+s*j+s)*d := by ring
      _ ≤ s*(b+d) := by rw [hz];exact hc
      _ = _ := by rw [←hb];ring
  omega

#print axioms transverse
#print axioms slab
#print axioms two
#print axioms multiple
end RectangularH3.Middle37.Double
