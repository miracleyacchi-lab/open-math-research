import Fee779
import Extra780
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 Backwards107.YearEnd CrossRange Fine
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 150000
variable {a b c e r l s:ℕ}

theorem size781 (ha : 48≤a) (ab : a≤b) (ll : l+2=a+b)
    (cc : 2*l≤c+54) (low : s*l≤e+72)
    (eq : r+e=a*b) (price : c*e≤r*l) : 3*s<a := by
  have t:=Nat.mul_le_mul_right e cc
  have v:=congrArg (fun i=>i*l) eq
  have z:=(show 3*l*e≤a*b*l+54*e by nlinarith only [t,v,price])
  have q:=Nat.mul_le_mul_left (3*l-54) low
  have x:=(show (3*l-54)*s≤a*b+216 by
    apply Nat.le_of_mul_le_mul_right (c:=l) _ (by omega)
    zify [show 54≤3*l by omega] at q ⊢
    nlinarith only [q,z])
  by_contra! neg
  have u:=Nat.mul_le_mul_left (3*l-54) neg
  have g:=congrArg (fun i=>a*i) ll
  have h:=Nat.mul_le_mul_left a ha
  zify [show 54≤3*l by omega] at x u
  nlinarith only [u,g,x,h,ha]

theorem wide781 (ha : 48≤a) (ab : a≤b) (ll : l+2=a+b)
    (cc : 2*l≤c+54) (low : s*l≤e+72)
    (eq : r+e=a*b) (price : c*e≤r*l) : 3*s*(a-20)≤(a-3*s)*b+216 := by
  have fit:=size781 ha ab ll cc low eq price
  have t:=Nat.mul_le_mul_right e cc
  have v:=congrArg (fun i=>i*l) eq
  have z:=(show 3*l*e≤a*b*l+54*e by nlinarith only [t,v,price])
  have q:=Nat.mul_le_mul_left (3*l-54) low
  have x:=(show (3*l-54)*s≤a*b+216 by
    apply Nat.le_of_mul_le_mul_right (c:=l) _ (by omega)
    zify [show 54≤3*l by omega] at q ⊢
    nlinarith only [q,z])
  have t1:=congrArg (fun u=>u*s) ll
  zify [show 54≤3*l by omega,fit.le,show 20≤a by omega] at x t1 ⊢
  linarith only [x,t1]

def narrow781 (a b c:ℕ):Prop :=
  let s:=(deficit a b c+72)/L a b
  8≤s ∧ s≤21 ∧ b<cut s ∧ 3*s<a ∧ 3*s*(a-20)≤(a-3*s)*b+216 ∧
    s*s≤L a b+3*s+12

theorem pin781 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (band:band772 a b c) (bad:¬GridSpan a b c (expected a b c)) :
    narrow781 a b c := by
  obtain ⟨cc,big,g⟩:=band
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have lp:0<L a b:=by omega
  have p:=pin742 st ha edge big bad
  let q:=deficit a b c/L a b
  have hq:q<23:=(Nat.div_lt_iff_lt_mul lp).mpr (by omega)
  have hq2:q*q≤L a b+q+12:=by
    have h:q*(q-1)≤L a b+12:=p.1.2.2.1
    rw [Nat.mul_sub,Nat.mul_one] at h;omega
  let s:=(deficit a b c+72)/L a b
  have hs:8≤s:=(Nat.le_div_iff_mul_le lp).mpr (by omega)
  have lo:s*L a b≤deficit a b c+72:=Nat.div_mul_le_self _ _
  have qs:q≤s:=Nat.div_le_div_right (by omega)
  have hi:deficit a b c+72<(s+1)*L a b:=(Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  have lo:s*L a b≤deficit a b c+72:=Nat.div_mul_le_self _ _
  have orig:deficit a b c<(q+1)*L a b:=(Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  have sl:s<q+2:=(Nat.div_lt_iff_lt_mul lp).mpr
    (by nlinarith only [orig,show 72≤L a b by omega])
  have miss:s*s≤L a b+3*s+12:=by
    have t:=Nat.mul_le_mul (show s≤q+1 by omega) (show s≤q+1 by omega)
    nlinarith only [t,hq2,show s≤q+1 by omega,qs]
  have up:a≤21*(s+1)-1:=by have h:a<21*(q+1):=p.1.2.1;omega
  have wide:b<4*((s+5)*(s+5)):=
    lt_of_lt_of_le p.2.1 (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (by omega)))
  have eq:expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have x:=(rawVolume (by omega) ab (show L a b≤c by omega)).1
  have price:c*deficit a b c≤expected a b c*L a b:=by nlinarith only [x,congrArg (fun t=>c*t) eq]
  have fit:=size781 ha ab ll cc.le lo eq price
  have w:=wide781 ha ab ll cc.le lo eq price
  have top:s≤23:=by omega
  have small:=small778 hs top
  have bp:67≤cut s:=small.1
  by_cases go:cut s≤b
  case neg =>
    have ht:s≤21:=by
      by_contra! h
      have :=small.2.2.1 h
      omega
    exact ⟨hs,ht,lt_of_not_ge go,fit,w,miss⟩
  have ml:minL s≤L a b:=by unfold minL;omega
  obtain ⟨j,h,hj,ee,low,high,cost,cash⟩:=select778 hs top ml lo hi
  have core:Within s j a b (L a b) (deficit a b c) h:=
    ⟨ab,by omega,w,miss,ll,ee,low,high⟩
  have all:sheet s=true:=by
    rcases le_or_gt s 22 with z|z
    · exact sheet777 hs z
    rw [show s=23 by omega];exact extra780
  unfold sheet at all
  dsimp only at all
  rw [Bool.and_eq_true] at all
  have sheet:cover 40 s j (max 48 (3*s+1)) (21*(s+1)-1) (cut s) (4*((s+5)*(s+5))-1)=true:=by
    rcases hj with rfl|rfl
    · exact all.1
    exact all.2
  have plan:=cover777 core 40 (by omega) up go (by omega) (by omega) sheet
  obtain ⟨pay,small⟩:=ready779 hs top ml cc.le lo hi price hj ee cost cash
  have rich:3*deficit a b c≤2*expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ lp
    nlinarith only [price,Nat.mul_le_mul_right (deficit a b c) (show 3*L a b≤2*c by omega)]
  exfalso
  exact bad (plan705 (j:=j) (by omega) ab edge (by omega) (by omega) (by omega)
    (by omega) (by omega) plan pay small)
#print axioms pin781
end RectangularH3.Upper.Ridge
