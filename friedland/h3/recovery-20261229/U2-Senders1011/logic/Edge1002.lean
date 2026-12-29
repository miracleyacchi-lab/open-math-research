import Init
namespace U2Bounds
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 85000
variable {a b d e m r h : Nat}

theorem saving (hd:16≤d) (ee:d*d≤e)
    (miss:(e/d+2-d)*(d+(a-3))<e) :
    (e/d+2-d)*(a-3)<d*(d-1) := by
  let x:=e/d+2-d
  have dp:0<d:=by omega
  have dm:=(Nat.le_div_iff_mul_le dp).mpr ee
  have ext:=congrArg (fun i=>i*d) (show x+d=e/d+2 by unfold x;omega)
  change (x+d)*d=(e/d+2)*d at ext
  rw [Nat.add_mul,Nat.add_mul] at ext
  have cover:=Nat.div_add_mod e d
  rw [Nat.mul_comm] at cover
  have last:=Nat.mod_lt e dp
  change x*(d+(a-3))<e at miss
  rw [Nat.mul_add] at miss
  change x*(a-3)<d*(d-1)
  rw[Nat.mul_sub d d 1,Nat.mul_one]
  omega

theorem lastTwo (ha:5≤a) (hb:25000≤b) (hd:52≤d) (hp:d≤53)
    (he:e+2=a+b+d) (large:e<a*(a-2+d)*d)
    (price:(e/d+2-d)*(a-3)<d*(d-1))
    (id:r+a*(a-2+d)=(a-1)*e) (cost:d*r≤e*h)
    (miss:∀p q:Nat,0<q → p≤b → p*d≤q*e → q*r≤p*h → False) : False := by
  have ge:9≤a:=by
    apply Classical.byContradiction
    intro h
    have w:=Nat.mul_le_mul (Nat.mul_le_mul (show a≤8 by omega)
      (show a-2+d≤59 by omega)) hp
    omega
  have small:=Nat.mul_le_mul hp (show d-1≤52 by omega)
  have lo:471≤e/d:=by
    apply (Nat.le_div_iff_mul_le (by omega:0<d)).mpr
    omega
  have eq:a=9:=by
    apply Classical.byContradiction
    intro h
    have w:=Nat.mul_le_mul (show 420≤e/d+2-d by omega) (show 7≤a-3 by omega)
    omega
  subst a
  have lim:e/d≤510:=by omega
  have h0:8*d-1≤h:=by
    apply Classical.byContradiction
    intro n
    have w:=Nat.mul_le_mul_left e (show h≤8*d-2 by omega)
    rcases (show d=52 ∨ d=53 by omega) with i|i <;> subst d <;> omega
  have p:=Nat.mul_le_mul_left (e-(e/d+1)) h0
  apply miss (e-(e/d+1)) (d-1) (by omega) (by omega)
  · rcases (show d=52 ∨ d=53 by omega) with i|i <;> subst d <;> omega
  · rcases (show d=52 ∨ d=53 by omega) with i|i <;> subst d <;> omega
#print axioms saving
#print axioms lastTwo
end U2Bounds
