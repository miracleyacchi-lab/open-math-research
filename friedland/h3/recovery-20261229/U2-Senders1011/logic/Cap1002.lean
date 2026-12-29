import Init
namespace U2Bounds
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 70000
variable {a b d e m s v : Nat}

/-- Every choice of the splitting point v gives an upper bound. -/
def cap1002 (d v:Nat) : Nat :=
  max (v*(v-2+d)*d) ((d-1+(d*(d-1)-1)/(v-2))*d)

theorem envelope (ha:5≤a) (hd:16≤d) (he:e+2=a+b+d) (large:e<a*(a-2+d)*d)
    (miss:d*d≤e → (e/d+2-d)*(d+(a-3))<e) (hv:3≤v) : b<cap1002 d v := by
  unfold cap1002
  by_cases av:a≤v
  · have c:=Nat.mul_le_mul (Nat.mul_le_mul av (show a-2+d≤v-2+d by omega)) (Nat.le_refl d)
    omega
  let q:=(d*(d-1)-1)/(v-2)
  by_cases ee:d*d≤e
  · suffices e<(d-1+q)*d by unfold q at this;omega
    apply Classical.byContradiction
    intro h0
    have h:=Nat.le_of_not_gt h0
    let x:=e/d+2-d
    have w:=miss ee
    have dp:0<d:=by omega
    have dm:= (Nat.le_div_iff_mul_le dp).mpr ee
    have hq:=(Nat.le_div_iff_mul_le dp).mpr h
    have ix:q<x:=by unfold x;omega
    have u:d*(d-1)-1<x*(v-2):=(Nat.div_lt_iff_lt_mul (by omega:0<v-2)).mp ix
    have up:=Nat.mul_le_mul_left x (show v-2≤a-3 by omega)
    have ext:=congrArg (fun i=>i*d) (show x+d=e/d+2 by unfold x;omega)
    change (x+d)*d=(e/d+2)*d at ext
    rw [Nat.add_mul,Nat.add_mul] at ext
    have cover:=Nat.div_add_mod e d
    rw [Nat.mul_comm] at cover
    have last:=Nat.mod_lt e dp
    rw[Nat.mul_sub,Nat.mul_one] at u
    change x*(d+(a-3))<e at w
    rw [Nat.mul_add] at w
    omega
  · have aCap:=Nat.mul_le_mul (show 1≤v by omega) (show d≤v-2+d by omega)
    rw [Nat.one_mul] at aCap
    have h1:=Nat.mul_le_mul_right d aCap
    omega

theorem low (hd:16≤d) (hb:25000≤b) (all:∀v:Nat,3≤v → b<cap1002 d v) : 52≤d := by
  have h:=all 8 (by decide)
  unfold cap1002 at h
  apply Classical.byContradiction
  intro small
  have p:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 8)
    (show 8-2+d≤57 by omega)) (show d≤51 by omega)
  have r:=Nat.mul_le_mul (show d≤51 by omega) (show d-1≤50 by omega)
  have t:=Nat.mul_le_mul (show d-1+(d*(d-1)-1)/(8-2)≤474 by omega)
    (show d≤51 by omega)
  omega
#print axioms envelope
#print axioms low
end U2Bounds
