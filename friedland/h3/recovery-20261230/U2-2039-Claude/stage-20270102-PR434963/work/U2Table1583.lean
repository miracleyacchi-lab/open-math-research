import U2Row
namespace RectangularH3.U2Jan.Check1583
open Row CertificateScope
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
def table : List (Nat × Nat × Nat) := [(5,7,15),(5,8,16),(5,8,18),(5,9,18),(5,9,19),(5,10,19),(5,10,21),(5,10,23),(5,11,19),(5,11,21),(5,11,22),(5,11,24),(5,11,26),(5,12,21),(5,12,22),(5,12,24),(5,12,25),(5,13,21),(5,13,22),(5,13,24),(5,14,22),(6,6,15),(6,7,16),(6,7,17),(6,7,19),(6,8,18),(6,8,20),(6,8,21),(6,9,18),(6,9,20),(6,9,22),(6,9,23),(6,9,26),(6,10,19),(6,10,21),(6,10,22),(6,10,24),(6,10,26),(6,11,20),(6,11,21),(6,11,23),(6,12,21),(7,7,17),(7,7,18),(7,7,20),(7,7,22),(7,8,18),(7,8,20),(7,8,21),(7,8,23),(7,8,25),(7,8,27),(7,9,19),(7,9,21),(7,9,22),(7,9,24),(7,10,20),(7,10,21),(7,10,22),(8,8,23),(8,8,24)]
def hit (a b d : Nat) :=
  let c := endpoint a b d
  if 5≤a ∧ a≤b ∧ valid a b d ∧ a*b*c≤1583 then decide ((a,b,c)∈table) else true

theorem scanned : Row.all (fun a => Row.all (fun b =>
    Row.all (hit a b) (3*b-(a+b-2)+1)) 15) 15 = true := by decide +kernel

theorem inside {a b c : Nat} (f : finite a b c) (v : a*b*c≤1583) : (a,b,c)∈table := by
  obtain ⟨d,ha,_,hab,_,hd,he,hq,hc,h1,h2,h3,h4,h5,h6⟩ := f
  have hb : b<15 := by
    apply Nat.lt_of_not_ge
    intro ge
    have k := Nat.mul_le_mul (Nat.mul_le_mul ha ge) (show 23≤c by omega)
    omega
  have ha' := Row.allAt (n:=15) (i:=a) scanned (by omega)
  have hb' := Row.allAt (n:=15) (i:=b) ha' hb
  have ht := Row.allAt (i:=d) (f:=hit a b) (n:=3*b-(a+b-2)+1) hb' (Nat.lt_succ_of_le hd)
  change c=endpoint a b d at hc
  subst c
  have ok : valid a b d := ⟨he,hq,h1,h2,h3,h4,h5,h6⟩
  unfold hit at ht
  dsimp only at ht
  rw [if_pos ⟨ha,hab,ok,v⟩] at ht
  exact of_decide_eq_true ht

#print axioms inside
end RectangularH3.U2Jan.Check1583
