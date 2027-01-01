import U2Stage27
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000

/-- Upper bound on twice the net amount still needed at a small weight,
    after the cyclic return of independent cells. -/
def unpaid (m l e g w : ℤ) :=
  2*(w+g)*(e-(w+g))-(m+2)*(2*l-w-2*m-5)*g

section
variable {m l e g w u d D z:ℤ}

theorem shift28 (hm:27≤m) (he:m*m+m≤e) (gp:1≤g) (gt:g≤2)
    (wp:0≤w) (ww:w≤2*m+1) (zp:0≤z) (zz:z≤2*m+1) :
    (w≤z → unpaid m l e g w ≤ unpaid m l e g z) ∧
    (z≤w → unpaid m l e g w ≤ unpaid m l e g z+4*e*(w-z)) := by
  have E : 20*m≤e := by nlinarith only [he,hm,mul_nonneg (show 0≤m-27 by omega) (show 0≤m by omega)]
  have hi := mul_le_mul_of_nonneg_left gt (show 0≤m+2 by omega)
  have lo := mul_le_mul_of_nonneg_left gp (show 0≤m+2 by omega)
  let A:=2*e-2*w-2*z-4*g+(m+2)*g
  have diff : unpaid m l e g w = unpaid m l e g z+A*(w-z) := by dsimp [A,unpaid];ring
  have within : 0≤A ∧ A≤4*e := by dsimp [A];omega
  constructor
  · intro h
    have :=mul_nonpos_of_nonneg_of_nonpos within.1 (show w-z≤0 by omega)
    omega
  intro h
  have :=mul_le_mul_of_nonneg_right within.2 (show 0≤w-z by omega)
  omega

theorem one28 (hm:27≤m) (he:m*m+m≤e) (eq:e=l+d) (base:l=m*d-u)
    (lo:m+1≤d) (hi:d≤m+2) (tiny:3≤u) (up:u≤d)
    (wp:0≤w) (ww:w≤2*m+1) (nn:0≤D) (bill:11*e*(w*d-l*1)≤50*D)
    (fail:2*D≤unpaid m l e 1 w) : False := by
  have ep:20*m≤e:=by nlinarith only [he,hm,sq_nonneg (m-27)]
  have sq:=mul_nonneg (show 0≤m-27 by omega) (show 0≤m by omega)
  by_cases small:w<m
  · have v:=(shift28 (l:=l) hm he (show 1≤(1:ℤ) by decide) (by decide) wp ww
      (show 0≤m-1 by omega) (by omega)).1 (by omega)
    unfold unpaid at v fail
    nlinarith only [v,fail,nn,base,hi,up,sq,hm,mul_le_mul_of_nonneg_left lo (show 0≤m by omega),congrArg (fun t=>m*t) eq]
  have v:=(shift28 (l:=l) hm he (show 1≤(1:ℤ) by decide) (by decide) wp ww
      (show 0≤m by omega) (by omega)).2 (by omega)
  have due:11*e*u+100*e*(w-m)≤50*D:=by
    have rise:=mul_le_mul_of_nonneg_right (show 100≤11*d by omega)
      (mul_nonneg (show 0≤e by omega) (show 0≤w-m by omega))
    nlinarith only [rise,bill,congrArg (fun t=>e*t) base]
  have fixed : unpaid m l e 1 m ≤ m*m+9*m+12+2*u := by
    unfold unpaid
    nlinarith only [eq,hi,base,congrArg (fun t=>m*t) eq]
  have reserve : 25*(m*m+9*m+12+2*u)<11*e*u := by
    have q:=mul_nonneg (show 0≤11*e-50 by omega) (show 0≤u-3 by omega)
    nlinarith only [q,he,hm,mul_nonneg (show 0≤m-27 by omega) (show 0≤8*m+24 by omega)]
  nlinarith only [fail,v,due,fixed,reserve]

theorem two28 (hm:27≤m) (he:m*m+m≤e) (eq:e=l+d) (base:l=m*d-u)
    (lo:m+1≤d) (hi:d≤m+2) (tiny:3≤u) (up:u≤d)
    (wp:0≤w) (ww:w≤2*m+1) (nn:0≤D) (bill:11*e*(w*d-l*2)≤50*D)
    (fail:2*D≤unpaid m l e 2 w) : False := by
  have sq:=mul_nonneg (show 0≤m-27 by omega) (show 0≤m by omega)
  have ep:20*m≤e:=by nlinarith only [he,hm,sq]
  by_cases small:w<2*m
  · have v:=(shift28 (l:=l) hm he (show 1≤(2:ℤ) by decide) (by decide) wp ww
      (show 0≤2*m-1 by omega) (by omega)).1 (by omega)
    unfold unpaid at v fail
    nlinarith only [v,fail,nn,eq,he,hi,sq,hm,congrArg (fun t=>m*t) eq,
      mul_le_mul_of_nonneg_left hi (show 0≤m by omega)]
  have v:=(shift28 (l:=l) hm he (show 1≤(2:ℤ) by decide) (by decide) wp ww
      (show 0≤2*m by omega) (by omega)).2 (by omega)
  have due:66*e+100*e*(w-2*m)≤50*D:=by
    have rise:=mul_le_mul_of_nonneg_right (show 100≤11*d by omega)
      (mul_nonneg (show 0≤e by omega) (show 0≤w-2*m by omega))
    nlinarith only [rise,bill,congrArg (fun t=>e*t) base,
      mul_le_mul_of_nonneg_left tiny (show 0≤e by omega)]
  have fixed : 25*unpaid m l e 2 (2*m)<66*e := by
    unfold unpaid
    nlinarith only [eq,hi,he,hm,sq,congrArg (fun t=>m*t) eq,
      mul_le_mul_of_nonneg_left hi (show 0≤m by omega)]
  nlinarith only [fail,v,due,fixed]

theorem large28 (hm:27≤m) (he:m*m+m≤e) (eq:e=l+d) (hi:d≤m+2)
    (wp:0≤w) (ww:w≤2*m+1) (gg:3≤g) (nn:0≤D)
    (fail:2*D≤unpaid m l e g w) : False := by
  have ep:26*m≤e:=by nlinarith only [he,hm,mul_nonneg (show 0≤m-27 by omega) (show 0≤m by omega)]
  have unit : 4*e<3*(2*l-w-2*m-5) := by omega
  have ratio:3*(w+g)≤2*(m+2)*g := by
    nlinarith only [ww,gg,mul_le_mul_of_nonneg_left gg (show 0≤2*m by omega)]
  have hit:=mul_lt_mul_of_pos_right unit (mul_pos (show 0<m+2 by omega) (show 0<g by omega))
  unfold unpaid at fail
  nlinarith only [hit,mul_le_mul_of_nonneg_right ratio (show 0≤e by omega),fail,nn,sq_nonneg (w+g)]

theorem credit28 {a b r : ℤ} (ab:a≤b) (aspect:2*b<3*a)
    (hl:l+2=a+b) (sum:r+e=a*b) (eq:e=l+d) (small:27*d≤e) (ep:834≤e) :
    11*(e*e)≤50*r := by
  have room:26*e≤27*(a+b):=by omega
  have vol:6*((a+b)*(a+b))≤25*(a*b):=by
    nlinarith only [mul_nonneg (show 0≤3*a-2*b by omega) (show 0≤3*b-2*a by omega)]
  nlinarith only [mul_self_le_mul_self (show 0≤26*e by omega) room,vol,sum,
    mul_nonneg (show 0≤e-834 by omega) (show 0≤e by omega),ep]

theorem bill28 {r c:ℤ} (ep:0<e) (eq:e=l+d)
    (cost:c*e≤r*l) (credit:11*(e*e)≤50*r)
    (pn:0≤w+g) (nn:0≤D) (low:1+r*w≤D+c*(w+g)) :
    11*e*(w*d-l*g)≤50*D := by
  by_cases small:w*d≤l*g
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)) (by omega)
  have key:r*(w*d-l*g)≤D*e:=by
    nlinarith only [mul_le_mul_of_nonneg_right cost pn,mul_le_mul_of_nonneg_right low ep.le,ep,
      congrArg (fun z=>r*w*z) eq]
  apply le_of_mul_le_mul_right _ ep
  nlinarith only [key,mul_le_mul_of_nonneg_right credit (show 0≤w*d-l*g by omega)]

#print axioms credit28
#print axioms bill28
#print axioms large28
end
#print axioms shift28
#print axioms one28
#print axioms two28
end RectangularH3.U2Jan
