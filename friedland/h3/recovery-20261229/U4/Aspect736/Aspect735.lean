import Uniform733
import Price734
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 Backwards107.YearEnd CrossRange
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 140000
variable {a b c e s l : ℕ}

/-- A low quotient in the second coordinate is covered by the earlier
    wide range. Keep the six-unit correction to the quotient here. -/
theorem lower735 (hs:8≤s) (ha:21*(s+1)≤a) (ab:a≤b) (ll:l+2=a+b)
    (lo:s*l≤e) (hi:e<(s+1)*l) (bad:e+(s+3)<(s+3)*b) :
    (350≤b ∧ e≤11*l) ∨ 4*(((e+6)/l+4)*((e+6)/l+4))≤b := by
  have right:3*b>s*(a-2):=by
    have hz:=congrArg (fun t=>s*t) ll
    rw [Nat.mul_sub,Nat.mul_two]
    have pp:=Nat.mul_le_mul_left s (show 2≤a by omega)
    have u:s*a<3*b+s*2:=by nlinarith only [lo,bad,hz,hs]
    omega
  have mid:3*b>21*s*(s+1)-2*s:=by
    have q:=Nat.mul_le_mul_left s ha
    rw [Nat.mul_sub] at right
    have v:21*s*(s+1)≤s*a:=by nlinarith only [q]
    omega
  have lp:0<l:=by omega
  rcases le_or_gt s 10 with h|h
  · have y:=Nat.mul_le_mul_left s (show 187≤a-2 by omega)
    have ev:=Nat.mul_le_mul_right l (show s+1≤11 by omega)
    exact .inl ⟨by omega,by omega⟩
  right
  have pos:=Nat.mul_le_mul_left s (show 11≤s by omega)
  have floor:(e+6)/l<s+2:=(Nat.div_lt_iff_lt_mul lp).mpr (by nlinarith only [hi,show 6≤l by omega])
  rcases le_or_gt ((e+6)/l) s with small|large
  · have key:4*((s+4)*(s+4))≤b:=by
      have u:21*s*(s+1)<3*b+2*s:=by omega
      nlinarith only [u,pos,h]
    exact (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (by omega))).trans key
  have strong: (s+1)*l≤e+6:=(Nat.le_div_iff_mul_le lp).mp large
  have z:=Nat.mul_le_mul_left (s+1) ha
  have u:=congrArg (fun t=>(s+1)*t) ll
  have key:4*((s+5)*(s+5))≤b:=by nlinarith only [z,u,strong,bad,pos,h]
  exact (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (by omega))).trans key

theorem aspect735 (st:Strict a b c) (edge:L a b+5≤c) (big:8*L a b<deficit a b c)
    (ord:21*(deficit a b c/L a b+1)≤a) : GridSpan a b c (expected a b c) := by
  have ab:=st.ordered₁
  have ha:48≤a:=by
    by_cases lp:0<L a b
    · have q:8≤deficit a b c/L a b:=(Nat.le_div_iff_mul_le lp).mpr big.le
      omega
    have ha0:=st.first
    unfold L at lp
    omega
  have ll:L a b+2=a+b:=by unfold L;omega
  have lp:0<L a b:=by omega
  let s:=deficit a b c/L a b
  have hs:8≤s:=(Nat.le_div_iff_mul_le lp).mpr big.le
  have lo : s*L a b≤deficit a b c:=Nat.div_mul_le_self _ _
  have hi : deficit a b c<(s+1)*L a b:=(Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  have eq:expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  obtain ⟨x,y⟩:=rawVolume (by omega) ab (show L a b≤c by omega)
  have z:=congrArg (fun t=>t*(L a b+c)) eq
  have price:c*deficit a b c≤expected a b c*L a b:=by nlinarith only [x,congrArg (fun t=>c*t) eq]
  have upper:a*b*L a b<(deficit a b c+1)*(L a b+c):=by nlinarith only [y,z]
  have long:=long734 hs ord ab ll upper hi
  by_cases cost:L a b+11≤s*(s-1)
  · exact freeCanonical ha ab (by omega) (cost.trans (Nat.le_add_right _ _))
  by_cases h:(s+3)*b≤deficit a b c+(s+3)
  · have hl:42*(s+1)≤L a b+2:=by omega
    obtain ⟨quota,floor,ceil⟩:=size734 hs ord ab ll (by omega)
    have rich:4*deficit a b c≤expected a b c:=by
      apply Nat.le_of_mul_le_mul_right _ lp
      nlinarith only [price,Nat.mul_le_mul_right (deficit a b c) long]
    exact plan705 (j:=s+3) (by omega) ab edge (by omega) (by omega) (by omega)
      (by omega) (by omega) (allot733 hs ord ab ll lo hi h quota)
      (pay734 hs hl lo hi long floor) (screen734 hs hl lo hi long price floor ceil)
  apply actualHighGrid668 a b c st ha (by omega) (by omega)
  rcases lower735 hs ord ab ll lo hi (by omega) with w|w
  · exact .inr (.inr (.inr (.inr (.inl w))))
  exact .inr (.inr (.inr (.inr (.inr ⟨by omega,w⟩))))
#print axioms aspect735
end RectangularH3.Upper.Ridge
