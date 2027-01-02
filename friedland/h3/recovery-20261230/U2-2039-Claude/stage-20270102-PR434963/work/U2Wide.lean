import U2CompactStrip
namespace RectangularH3.U2Jan.Compact
open CentralRate CentralPlan CentralRounding CentralCycle
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6200000
variable {a b c t m D F L r s i z : ℕ} {T : Table}

theorem more (h : Params a b c t r s m D)
    (d0 : 90≤D) (dt : 2*D+6≤t) (bd : t<3*(D+2))
    (_abs : b≤7*t) (du : 7*D+120≤b) (ff : F=2*D+16)
    (reserve : a*(D+1)≤s) :
    Test b c r (D+2) F (fun i : Fin a => shifted (tab a b c t r s m D) (Room.base D F) i.val) := by
  let T := tab a b c t r s m D
  have ha := h.lo
  have hu := h.up
  have hp : 0<a := by omega
  have hb := h.hb
  have cc := h.cc
  have md := h.dd
  have pr : 10≤F-2*(D+2) := by omega
  have pay : 5*m+F*(2*D+2)<m*D := by
    have w := Nat.mul_le_mul_right (D-5) (show 4*D+60 ≤ m by omega)
    have lhs : (4*D+60)*(D-5)+(4*D+60)*5=(4*D+60)*D := by
      rw [←Nat.mul_add,Nat.sub_add_cancel (by omega : 5≤D)]
    have rhs : m*(D-5)+m*5=m*D := by
      rw [←Nat.mul_add,Nat.sub_add_cancel (by omega : 5≤D)]
    rw [ff]
    nlinarith only [w,d0,lhs,rhs]
  have W := raw h
  have bw (i : ℕ) (hi : i<a) : T.C i+F*(2*D+2)<m*D := by
    have p : 8*T.C i≤7*(2*b+t+4)+32 := W.width i hi
    omega
  refine ⟨ha,hu,by omega,fun i => ?_⟩
  have n (k : ℕ) : m≤M a r k ∧ M a r k≤m+1 := by
    rw [h.size];exact CentralRounding.range hp _ _
  have v := n i.val
  have w := n (i.val+1)
  have y := n (i.val+2)
  have di (k : Fin a) : shared59 b r k=T.d k.val := by
    rw [shared59,Room.nextM hp];rfl
  have hl : c-2*(m+1)≤T.l i.val ∧ T.l i.val≤F := by
    dsimp only [T,tab];omega
  have dk := (W.source i.val i.isLt).2.2.2
  have ek := (W.source (prev59 i).val (prev59 i).isLt).2.2.2
  have xi := bands W.toShape i.isLt (by omega) (bw i.val i.isLt)
  have xj := bands W.toShape (prev59 i).isLt (by omega) (bw _ (prev59 i).isLt)
  have fuel : D+1≤T.sigma i.val := by
    have e : D+1≤s/a := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm];exact reserve)
    exact e.trans (CentralRounding.range hp _ _).1
  have budget := cover W.toShape i.isLt (by omega) fuel (Room.base D F)
  have zz : T.N i.val + (M a r (i.val+1)+M a r (i.val+2))=r := (others ha h.size (i.val+1)).1
  have eq : T.prev i.val=(prev59 i).val := rfl
  change T.K i.val*T.l i.val + shifted T (Room.base D F) i.val*T.d i.val ≤
    T.N i.val + T.M i.val*T.d i.val + shifted T (Room.base D F) (T.prev i.val)*T.d (T.prev i.val) at budget
  rw [eq] at budget
  have sum : b+T.d i.val=count59 r i+count59 r (next59 i) := by
    rw [Room.nextM hp]
    change b+(M a r i.val+M a r (i.val+1)-b)=M a r i.val+M a r (i.val+1)
    omega
  have extra := Nat.mul_le_mul_right (T.l i.val) pr
  have n0 : T.M i.val=count59 r i := rfl
  change T.d i.val≤D+2 at dk
  change T.d (prev59 i).val≤D+2 at ek
  change F+1 ≤ shifted T _ i.val ∧ shifted T _ i.val+F≤T.M i.val at xi
  change F+1 ≤ shifted T _ (prev59 i).val ∧ _ at xj
  unfold good
  dsimp only
  rw [di,di]
  refine ⟨sum,dk,xi.1,xi.2,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [A,(cycle59 (by omega) (next59 i)).1,Room.twice hp,Room.nextM hp,Nat.add_comm (M a r (i.val+2)) (M a r (i.val+1)),←n0]
    dsimp only [T,tab] at *
    omega

theorem widerRates (lo : 5≤a) (up : a≤8) (hb : 2001≤b) (low : b≤7*t) (high : 3*t+150≤b)
    (hl : L+2=a+b) (rk : r=CertificateScope.rank a b (L+t)) (ms : m=r/a) (dd : D=2*m-b) :
    b+D=2*m ∧ t<3*(D+2) ∧ 7*D+120≤b ∧ 2*D+6≤t := by
  have rank : r=(a*b*(L+t)+(2*L+t-1))/(2*L+t) := by
    rw [rk,CertificateScope.rank,show a+b-2=L by omega,show L+(L+t)=2*L+t by omega]
  obtain ⟨hm,dn,du,dt⟩ := removeFloors lo hb hl up (by omega) (by omega) rank ms
  rw [←dd] at dn du dt
  have d0 : t<3*(D+2) := by
    have k := Nat.mul_le_mul_left (D+2) (show 2*L+t≤3*b by omega)
    rw [Nat.mul_left_comm (D+2) 3,Nat.mul_comm (D+2) b] at k
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    rw [Nat.mul_left_comm b 3]
    omega
  have d1 : 7*D+120≤b := by
    have k := Nat.mul_le_mul_left b (show 7*t+300≤2*L+t by omega)
    have v := Nat.mul_le_mul_left 615 (show 2*L+t≤2*b+b/3+12 by omega)
    have z : (5*(7*D+120))*(2*L+t) ≤ (5*b)*(2*L+t) := by
      rw [Nat.mul_assoc,Nat.mul_assoc 5 b,Nat.add_mul,Nat.mul_assoc 7]
      rw [Nat.mul_add,Nat.mul_left_comm b 7,Nat.mul_comm b 300] at k
      omega
    have hz := Nat.le_of_mul_le_mul_right z (show 0<2*L+t by omega)
    omega
  have d2 : 2*D+6≤t := by
    have k := Nat.mul_le_mul_right t (show 15*b≤7*(2*L+t) by omega)
    rw [Nat.mul_assoc 15,Nat.mul_assoc 7,Nat.mul_comm (2*L+t) t] at k
    have z : 15*(5*D)<35*t+30 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=2*L+t)
      rw [Nat.add_mul,Nat.mul_assoc 15,Nat.mul_assoc 5,Nat.mul_assoc 35]
      omega
    omega
  exact ⟨by omega,d0,d1,d2⟩

theorem larger (lo : 5≤a) (up : a≤8) (hb : 2001≤b) (low : b≤7*t) (high : 3*t+150≤b)
    (hc : c=a+b-2+t) (fuel : Ample a b c) : GridSpan a b c (expected a b c) := by
  let L := a+b-2
  let R := CertificateScope.rank a b c
  let m := R/a
  let D := 2*m-b
  let s := R*(L+c)-a*b*c
  have hl : L+2=a+b := by unfold L;omega
  have cc : c=L+t := hc
  have rank : R=CertificateScope.rank a b (L+t) := by rw [←cc]
  obtain ⟨dd,bd,du,dt⟩ := widerRates lo up (by omega) low high hl rank (show m=R/a from rfl)
    (show D=2*m-b from rfl)
  have rk : R=(a*b*c+(L+c-1))/(L+c) := rfl
  obtain ⟨deficit,bound,ss⟩ := CentralRounding.rounded lo (by omega) hl rk rfl (show s=_ from rfl)
  have h : Params a b c t R s m D := ⟨lo,up,by omega,rfl,dd,by omega,by omega,
    by omega,ss,by omega,deficit,by omega⟩
  unfold Ample at fuel
  rw [←Room.rank_eq lo] at fuel ⊢
  exact grid (more h (by omega) dt bd low du rfl fuel)

theorem largerDiv (lo : 5≤a) (up : a≤8) (hb : 2001≤b)
    (low : b≤7*t) (high : 3*t+150≤b) (hc : c=a+b-2+t)
    (dv : a ∣ expected a b c) : GridSpan a b c (expected a b c) := by
  rw [←Room.rank_eq lo] at dv
  obtain ⟨m,hm⟩ := dv
  let L := a+b-2
  let D := 2*m-b
  let F := (m-1)/2
  have hl : L+2=a+b := by unfold L;omega
  have cc : c=L+t := hc
  obtain ⟨dd,bd,du,dt⟩ := widerRates lo up hb low high hl
    (m:=m) (r:=a*m) (by rw [←cc,hm]) (Nat.mul_div_cancel_left _ (by omega)).symm (show D=_ from rfl)
  have f0 : 2*F≤m-1 ∧ m-1<2*F+2 := by unfold F;omega
  refine equal (D:=D) (F:=F) (l:=c-2*m) lo up hm.symm dd (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) ?_
  have e := Nat.mul_le_mul_right (c-2*m) (show 10≤F-2*D by omega)
  omega

theorem wideStrip (lo : 5≤a) (up : a≤8) (hb : 2001≤b) (low : b≤7*t) (high : 3*t+150≤b)
    (hc : c=a+b-2+t) (h : a ∣ expected a b c ∨ Ample a b c) :
    GridSpan a b c (expected a b c) :=
  h.elim (largerDiv lo up hb low high hc) (larger lo up hb low high hc)
#print axioms wideStrip
end RectangularH3.U2Jan.Compact
