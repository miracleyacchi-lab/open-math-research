import Range850
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 159000
variable {a b s l j e c h r:ℕ}
theorem cost851 (hs:8≤s) (hl:122≤l) (loe:s*l≤e+72)
    (eq:e+h=j*l) (cut:(j+1)*(j+2)+l/(s-2)+1≤h) :
    2*(e*e)+(j+1)*(e-l)*(2*j+3)≤(j+1)*(e-l)*(2*l) ∧
    e*e≤(j+1)*l*(e-l) := by
  have bound:(s-2)*l≤e-l:=by
    rw [Nat.sub_mul];have g:=Nat.mul_le_mul_right l hs;omega
  have el:l≤e:=by have g:=Nat.mul_le_mul_right l hs;omega
  have z:l<(l/(s-2)+1)*(s-2):=(Nat.div_lt_iff_lt_mul (by omega:0<s-2)).mp (by omega)
  have price:l*l≤(h-(j+1)*(j+2))*(e-l):=by
    have x:=Nat.mul_le_mul (show l/(s-2)+1≤h-(j+1)*(j+2) by omega) bound
    exact le_trans (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right l z.le) x
  have w:=congrArg (fun u=>u*(e-l)) eq
  have g:=Nat.mul_le_mul_left (j+1) (show 0≤e-l by omega)
  have rem:(j+1)*(j+2)≤h:=((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans cut
  zify [el,rem] at price w g ⊢
  constructor
  · linarith only [price,w,g]
  have k:=mul_nonneg (show (0:ℤ)≤(j+1)*(j+2) by positivity)
    (show (0:ℤ)≤(e:ℤ)-l by omega)
  linarith only [price,w,k]
theorem peak851 (lp:122≤l) (he:5*l≤e) (cc:2*l≤c+54)
    (wid:e*(2*j-1)≤3*l*l) :
    (5*e-25*l)*(e*(2*j-1))+32*(e*l)*l≤32*(c*(e-l))*l := by
  have a:=Nat.mul_le_mul_left (5*e-25*l) wid
  have p:=Nat.mul_le_mul_left (e-l) (show 3*l≤2*c by omega)
  have q:=Nat.mul_le_mul_left l p
  zify [show 25*l≤5*e by omega,show l≤e by omega] at a q ⊢
  have z:=mul_nonneg (sq_nonneg (l:ℤ)) (show (0:ℤ)≤e+27*l by positivity)
  linarith only [a,q,z]



theorem select851 (lp:122≤l) (lt:l≤215)
    (lo:12*l≤e+72) (hi:e+72<13*l)
    (left:(e/l)*(e/l-1)+2*min (e/l) (e%l)≤l+10) :
    ∃ j h, (j=14 ∨ j=15) ∧ e+h=j*l ∧ low 12 j l≤h ∧ h≤high 12 j l ∧
      (j+1)*(j+2)+l/10+1≤h ∧
      e≤(if 146≤l then 13*l-73 else 12*l+(l-122)/2) := by
  have thin (sm:l<146) : e≤12*l+(l-122)/2 := by
    rcases lt_or_ge e (12*l) with h|h
    · omega
    have a:12≤e/l:=(Nat.le_div_iff_mul_le (by omega:0<l)).mpr h
    have b:e/l<13:=(Nat.div_lt_iff_lt_mul (by omega:0<l)).mpr (by omega)
    have u:=Nat.div_add_mod' e l
    rw [show e/l=12 by omega] at u left
    omega
  have top:e≤(if 146≤l then 13*l-73 else 12*l+(l-122)/2):=by
    split
    · omega
    exact thin (by omega)
  by_cases cut:e+((14+1)*(14+2)+l/10+1)≤14*l
  · refine ⟨14,14*l-e,.inl rfl,by omega,?_,?_,by omega,top⟩
    · unfold low;rw [if_pos rfl];omega
    unfold high;rw [if_pos rfl];omega
  refine ⟨15,15*l-e,.inr rfl,by omega,?_,?_,by omega,top⟩
  · unfold low;rw [if_neg (by decide:¬15=12+2)];omega
  unfold high;rw [if_neg (by decide:¬15=12+2),show 12-2=10 by rfl];omega

theorem rise851 (ha:48≤a) (ab:a≤b) (edge:L a b+5≤c)
    (eq:expected a b c+deficit a b c=a*b) (hi:deficit a b c+72<13*L a b)
    (long:178≤L a b) : 2*L a b≤c+48 := by
  by_contra! small
  have ll:L a b+2=a+b:=by unfold L;omega
  have more:=Nat.mul_le_mul (show deficit a b c+1≤13*L a b by omega) (show c+L a b≤3*L a b-48 by omega)
  have bill:=(rawVolume (by omega) ab (show L a b≤c by omega)).2
  have size:48*(L a b-46)≤a*b:=by
    have p:=Nat.mul_le_mul_left (a-48) (show 48≤b by omega)
    zify [ha,show 46≤L a b by omega] at p ⊢
    nlinarith [ll]
  have area:=Nat.mul_le_mul_right (L a b) size
  have vol:=congrArg (fun t=>t*(c+L a b)) eq
  have m:=Nat.mul_le_mul_right (L a b) long
  zify [show 48≤3*L a b by omega,show 46≤L a b by omega] at more area
  nlinarith only [area,more,vol,bill,m,long]

theorem ready851 (lp:122≤l) (lt:l≤215) (cc:2*l<c+54)
    (lo:12*l≤e+72) (hi:e+72<13*l) (price:c*e≤r*l)
    (rise:178≤l → 2*l≤c+48) (hj:j=14 ∨ j=15) (eq:e+h=j*l) (cut:(j+1)*(j+2)+l/10+1≤h) :
    pay700 l e c j ∧ screen705 l e c r j := by
  have he:5*l≤e:=by omega
  obtain ⟨cost,main⟩:=cost851 (s:=12) (j:=j) (by decide) lp lo eq cut
  have bill:l+73≤h ∧ (j+1)*j≤h ∧ l≤2*(c-l) ∧ (l<201 → 253≤h):=by
    rcases hj with rfl|rfl <;> omega
  have major:l*l≤(j*l-e)*(c-l):=by
    rcases lt_or_ge l 178 with h1|h1
    · have p:=Nat.mul_le_mul (show 253≤j*l-e by omega) (show l-53≤c-l by omega)
      have z:=Nat.mul_le_mul_left (l-122) (show l≤177 by omega)
      zify [show 53≤l by omega,show 122≤l by omega] at p z
      nlinarith
    have p:=Nat.mul_le_mul (show l+73≤j*l-e by omega) (show l-48≤c-l by have:=rise h1;omega)
    zify [show 48≤l by omega] at p
    nlinarith
  have minor:l*l≤(e-l)*(c-l):=by
    have z:=Nat.mul_le_mul (show 2*l≤e-l by omega) bill.2.2.1
    nlinarith only [z]
  have small:e*(2*j-1)≤3*l*l:=by
    have z:=Nat.mul_le_mul (show e≤13*l-73 by omega) (show 2*j-1≤29 by omega)
    zify [show 73≤13*l by omega] at z
    nlinarith [Nat.mul_le_mul_left (l-122) lp]
  refine ⟨⟨?_,by omega,main,major,minor⟩,?_⟩
  · rw [show l-(j+1)+1=l-j by omega,Nat.mul_sub,Nat.add_mul,one_mul];omega
  exact screen760 (by omega) he (by omega) price (by omega) (by omega) cost (peak851 lp he cc.le small)
#print axioms select851
#print axioms ready851
end RectangularH3.Upper.Ridge.Fine
