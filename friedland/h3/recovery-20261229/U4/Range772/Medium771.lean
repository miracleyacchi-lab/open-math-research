import Ready770
import Lower758
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 Backwards107.YearEnd CrossRange Windows
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 150000
variable {a b c e r l s:ℕ}

theorem wide771 (ha : 48≤a) (ab : a≤b) (ll : l+2=a+b)
    (cc : 2*l≤c+54) (low : s*l≤e+60)
    (eq : r+e=a*b) (price : c*e≤r*l) : 3*s*(a-20)≤(a-3*s)*b+180 := by
  have fit:=size739 ha ab ll cc low eq price
  have t:=Nat.mul_le_mul_right e cc
  have v:=congrArg (fun i=>i*l) eq
  have z:=(show 3*l*e≤a*b*l+54*e by nlinarith only [t,v,price])
  have q:=Nat.mul_le_mul_left (3*l-54) low
  have x:=(show (3*l-54)*s≤a*b+180 by
    apply Nat.le_of_mul_le_mul_right (c:=l) _ (by omega)
    zify [show 54≤3*l by omega] at q ⊢
    nlinarith only [q,z])
  have t1:=congrArg (fun u=>u*s) ll
  zify [show 54≤3*l by omega,fit.le,show 20≤a by omega] at x t1 ⊢
  linarith only [x,t1]

theorem through771 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (big:23*L a b≤deficit a b c+60) :
    GridSpan a b c (expected a b c) := by
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have lp:0<L a b:=by omega
  rcases le_or_gt (110*L a b) (deficit a b c) with g|g
  · exact big756 st ha edge g
  rcases le_or_gt (c+54) (2*L a b) with v|cc
  · exact lower757 ha ab edge v
  by_contra bad
  have p:=pin742 st ha edge (by omega) bad
  let q:=deficit a b c/L a b
  have hq:q<110:=(Nat.div_lt_iff_lt_mul lp).mpr g
  have hq2:q*q≤L a b+q+12:=by
    have h:q*(q-1)≤L a b+12:=p.1.2.2.1
    rw [Nat.mul_sub,Nat.mul_one] at h;omega
  let s:=(deficit a b c+60)/L a b
  have hs:23≤s:=(Nat.le_div_iff_mul_le lp).mpr big
  have lo:s*L a b≤deficit a b c+60:=Nat.div_mul_le_self _ _
  have qs:q≤s:=Nat.div_le_div_right (by omega)
  have hi:deficit a b c+60<(s+1)*L a b:=(Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  have lo:s*L a b≤deficit a b c+60:=Nat.div_mul_le_self _ _
  have orig:deficit a b c<(q+1)*L a b:=(Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  have sl:s<q+2:=(Nat.div_lt_iff_lt_mul lp).mpr
    (by nlinarith only [orig,show 60≤L a b by omega])
  have miss:s*s≤L a b+3*s+12:=by
    have t:=Nat.mul_le_mul (show s≤q+1 by omega) (show s≤q+1 by omega)
    nlinarith only [t,hq2,show s≤q+1 by omega,qs]
  have up:a≤21*(s+1)-1:=by have h:a<21*(q+1):=p.1.2.1;omega
  have wide:b<4*((s+5)*(s+5)):=
    lt_of_lt_of_le p.2.1 (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (by omega)))
  have eq:expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have x:=(rawVolume (by omega) ab (show L a b≤c by omega)).1
  have price:c*deficit a b c≤expected a b c*L a b:=by nlinarith only [x,congrArg (fun t=>c*t) eq]
  have fit:=size739 ha ab ll cc.le lo eq price
  have w:=wide771 ha ab ll cc.le lo eq price
  obtain ⟨j,h,hj,ee,low,high,cut,cash⟩:=select769 hs miss lo hi
  have core:Within s j a b (L a b) (deficit a b c) h:=
    ⟨ab,by omega,w,miss,ll,ee,low,high⟩
  have all:=sheet768 hs (by omega)
  unfold sheet at all
  dsimp only at all
  rw [Bool.and_eq_true] at all
  have sheet:cover 40 s j (3*s+1) (21*(s+1)-1) (3*s+1) (4*((s+5)*(s+5))-1)=true:=by
    rcases hj with rfl|rfl
    · exact all.1
    exact all.2
  have plan:=cover768 core 40 fit up (fit.trans_le ab) (by omega) (by omega) sheet
  obtain ⟨pay,small⟩:=ready770 hs miss cc.le lo hi price hj ee cut cash
  have rich:3*deficit a b c≤2*expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ lp
    nlinarith only [price,Nat.mul_le_mul_right (deficit a b c) (show 3*L a b≤2*c by omega)]
  exact bad (plan705 (j:=j) (by omega) ab edge (by omega) (by omega) (by omega)
    (by omega) (by omega) plan pay small)
#print axioms through771
end RectangularH3.Upper.Ridge
