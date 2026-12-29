import Bounds736
namespace RectangularH3.Upper.Ridge
open Paper89 V24U2 SixCost.Source29 Backwards107 Link CrossRange
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 152000
variable {a b c s l e d r w : ℕ}

/-- The slack 60 absorbs the entire strip left between the two cutoffs.
    The same assignment works because s(a-2) dominates this slack. -/
theorem tall739 (ha : 48≤a) (_ab : a≤b) (ll : l+2=a+b)
    (hs : 8≤s) (fit : 3*s<a) (lo : s*l≤e+60)
    (hd : (e+(s+2))/b=s) : Feasible a b e (s+2) := by
  let x:=(e+(s+2))%b
  let n:=a-1-2*s
  have num : 2*((s+2)*(s+2))≤x := by
    have eq : b*s+x=e+(s+2):=by
      simpa only [hd] using Nat.div_add_mod (e+(s+2)) b
    have z:=congrArg (fun u=>s*u) ll
    have room : 2*((s+2)*(s+2))+s+58≤s*a := by
      by_cases ten : 16≤s
      · nlinarith only [Nat.mul_le_mul_left s (show 3*s+1≤a by omega),
          Nat.mul_le_mul_left s ten,ten]
      have floor:=Nat.mul_le_mul_left (s-8) (show s≤15 by omega)
      have v:=Nat.mul_le_mul_left s ha
      zify [hs] at floor
      nlinarith only [v,floor,hs]
    nlinarith only [eq,z,room,lo]
  have paid : (s+2)*(s+2)+(s+2)*(s+1)*(a-(s+2+1))≤x*n := by
    have hx:=Nat.mul_le_mul_right n num
    have h:=(Nat.mul_le_mul_left (s+2) (show s+2+(s+1)*(a-(s+2+1))≤2*(s+2)*n by
      have z:=Nat.mul_le_mul_left (s+1) (show a-(s+2+1)≤2*n by unfold n;omega)
      nlinarith only [z,show s+2≤2*n by unfold n;omega]))
    nlinarith only [hx,h]
  have vn : n≤V a (s+2) (s+1) (s+1) := by
    unfold V n
    rw [show s+2+1-(s+1)=2 by omega,show s+1-1=s by omega]
    omega
  have pn : 1≤P a (s+2) (s+1) (s+1):=
    le_min ((show 1≤n by unfold n;omega).trans vn) (by omega)
  have un : n≤U a (s+2) (s+1) (s+1):=le_min vn (by unfold n;omega)
  have xn : n≤H a (s+2) (s+1) (s+1):=le_min vn (un.trans (Nat.le_add_left _ _))
  unfold Feasible
  dsimp only
  rw [hd,show s+2+1-(s+1)=2 by omega,show s+1-1=s by omega,
    show s+2+1-s=3 by omega]
  unfold after
  refine ⟨by omega,by omega,by omega,fun _=>by omega,?_,?_,?_⟩
  · exact le_trans (show (s+2)*(s+2)≤x*1 by omega)
      (le_trans (Nat.mul_le_mul_left x pn) (Nat.le_add_right _ _))
  · exact le_trans ((Nat.le_add_left _ _).trans paid)
      (le_trans (Nat.mul_le_mul_left x un) (Nat.le_add_right _ _))
  exact paid.trans ((Nat.mul_le_mul_left x xn).trans (Nat.le_add_right _ _))

theorem alloc739 (ha : 48≤a) (ab : a≤b) (ll : l+2=a+b) (hs : 8≤s)
    (fit : 3*s<a) (wide : 4*((s+4)*(s+4))≤b)
    (lo : s*l≤e+60) (top : e<(s+1)*l) :
    Feasible a b e (s+2) := by
  have db : s≤(e+(s+2))/b := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<b)).mpr
    have z:=Nat.mul_le_mul_left s (show b+46≤l by omega)
    rw [Nat.mul_add] at z
    omega
  by_cases h : (e+(s+2))/b=s
  · exact tall739 ha ab ll hs fit lo h
  let d:=(e+(s+2))/b+1
  have dl : s+2≤d:=by unfold d;omega
  have dh : d≤2*s+2:=by
    have u:=(Nat.div_lt_iff_lt_mul (by omega : 0<b)).2
      (show e+(s+2)<(2*s+2)*b by
       have g:=Nat.mul_le_mul_left (s+1) (show l+2≤2*b by omega)
       nlinarith only [g,top,hs])
    unfold d;omega
  let n:=a-2*s-3
  have cost (k : ℕ) (fund : k*((s+2)*(d+1))≤b-1)
      (v : a-(s+2+1)≤k*n) (t : s+2≤k*n) :
      (s+2)*(s+2)+(s+2)*d*(a-(s+2+1))≤(b-1)*n := by
    have z1:=Nat.mul_le_mul_right n fund
    have z2:=Nat.mul_le_mul_left ((s+2)*d) v
    have z3:=Nat.mul_le_mul_left (s+2) t
    nlinarith only [z1,z2,z3]
  have bs : 1≤b:=by omega
  have z : (s+2)*(s+2)+(s+2)*d*(a-(s+2+1))≤(b-1)*n := by
    by_cases x : 3*s+3≤a
    · refine cost 2 ?_ (by unfold n;omega) (by unfold n;omega)
      have t:=Nat.mul_le_mul_left (s+2) (show d+1≤2*s+3 by omega)
      zify [bs] at wide t ⊢
      nlinarith only [wide,t,hs]
    have u : d≤s+2:=by
      have f : e+(s+2)<(s+2)*b:=by
        have g:=Nat.mul_le_mul_left (s+1) (show l≤3*s+b by omega)
        nlinarith only [top,g,wide,hs,Nat.zero_le (s*s)]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0<b)).2 f
    refine cost 3 ?_ (by unfold n;omega) (by unfold n;omega)
    have t:=Nat.mul_le_mul_left (s+2) (show d+1≤s+3 by omega)
    zify [bs] at wide t ⊢
    nlinarith only [wide,t,hs,Nat.zero_le (s*s)]
  have sj : (s+2)*(s+2)≤b-1:=by
    zify [bs] at wide ⊢
    nlinarith only [wide,hs,Nat.zero_le (s*s)]
  refine transport ha (by omega) (by omega : 2≤d) (by omega) rfl z sj (by omega)
    (by unfold n;omega) (by unfold n;omega) (by unfold n;omega) ?_
  by_cases h : d=s+2
  · rw [h,show s+2-1=s+1 by omega,show s+2+1-(s+1)=2 by omega]
    unfold n;omega
  have t:=Nat.mul_le_mul_right (d-1) (show s+2+1-(d-1)≤1 by omega)
  rw [one_mul] at t
  unfold n;omega
theorem size739 (ha : 48≤a) (ab : a≤b) (ll : l+2=a+b)
    (cc : 2*l≤c+54) (low : s*l≤e+60)
    (eq : r+e=a*b) (price : c*e≤r*l) : 3*s<a := by
  have t:=Nat.mul_le_mul_right e cc
  have v:=congrArg (fun i=>i*l) eq
  have z:=(show 3*l*e≤a*b*l+54*e by nlinarith only [t,v,price])
  have q:=Nat.mul_le_mul_left (3*l-54) low
  have x:=(show (3*l-54)*s≤a*b+180 by
    apply Nat.le_of_mul_le_mul_right (c:=l) _ (by omega)
    zify [show 54≤3*l by omega] at q ⊢
    nlinarith only [q,z])
  by_contra! neg
  have u:=Nat.mul_le_mul_left (3*l-54) neg
  have g:=congrArg (fun i=>a*i) ll
  have h:=Nat.mul_le_mul_left a ha
  zify [show 54≤3*l by omega] at x u
  nlinarith only [u,g,x,h,ha]

theorem broad739 (hl : 540≤l) (cc : 2*l≤c+54)
    (bottom : 6*l≤e) (low : s*l≤e+60) (high : e+60<(s+1)*l) :
    e+2*l<(s+3)*l ∧ (s+3)*l≤2*e ∧ l*l≤((s+3)*l-e-l)*(c-l) := by
  rw [Nat.add_mul s 3 l]
  rw [Nat.add_mul s 1 l,Nat.one_mul] at high
  refine ⟨by omega,by omega,?_⟩
  have z:=Nat.mul_le_mul (show l+60≤s*l+3*l-e-l by omega) (show l-54≤c-l by omega)
  refine le_trans ?_ z
  zify [show 54≤l by omega]
  nlinarith only [hl]

theorem works739 (ha : 48≤a) (_ab : a≤b) (ll : l+2=a+b)
    (cc : 2*l≤c+54) (hs : 8≤s) (fit : 3*s<a)
    (wide : 4*((s+4)*(s+4))≤b) (bottom : 6*l≤e)
    (low : s*l≤e+60) (high : e+60<(s+1)*l)
    (eq : r+e=a*b) (price : c*e≤r*l) : Paper89.Test a b c r (s+3) := by
  have lens : L a b=l:=by unfold L;omega
  have pos : 540≤l:=by
    have h:=Nat.mul_le_mul (show 12≤s+4 by omega) (show 12≤s+4 by omega)
    omega
  have top : e<(s+1)*l:=by omega
  have cash:=cash643 ha ll (by omega) fit wide top eq
  obtain ⟨hi,cap,cost⟩:=broad739 pos cc bottom low high
  have z:=Nat.mul_le_mul_left s hs
  have right : 2*((s+3)*(s+3))≤b:=by nlinarith only [wide,hs,z]
  have width : 5*(s+3)≤b:=by nlinarith only [wide,hs,z]
  have reserve : e+(s+3+1)≤r := by
    rw [Nat.add_mul s 3 l] at cash
    rw [Nat.add_mul s 1 l,Nat.one_mul] at top
    omega
  have fund : e≤(s+3)*(l-(s+3)+1):=by
    rw [Nat.mul_add,Nat.mul_sub,Nat.mul_one];omega
  unfold Paper89.Test
  dsimp only
  rw [lens,show a*b-r=e by omega]
  refine ⟨by omega,by omega,by omega,by omega,by omega,reserve,fund,?_⟩
  intro i
  unfold Paper89.cut
  split
  · exact large (by omega) (by omega) (by omega) hi.le cap cost price i.isLt
  next h =>
    have bound:=Nat.mul_le_mul_left ((s+1)*(s+1)) (show i.val≤a+s by omega)
    exact thin ha ll (by omega) (by omega) (by omega) (by omega) width bottom hi top
      ((Nat.add_le_add_right bound _).trans cash) price i.isLt (by omega)

theorem edge739 (st : Strict a b c) (ha : 48≤a) (cc : 2*L a b≤c+54)
    (big:8*L a b<deficit a b c)
    (wide:4*((deficit a b c/L a b+5)*(deficit a b c/L a b+5))≤b) :
    GridSpan a b c (expected a b c) := by
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have lp:0<L a b:=by omega
  let s:=(deficit a b c+60)/L a b
  have lo:s*L a b≤deficit a b c+60:=Nat.div_mul_le_self _ _
  have high:deficit a b c+60<(s+1)*L a b:=(Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  have orig:deficit a b c<(deficit a b c/L a b+1)*L a b:=(Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  have hs:8≤s:=(Nat.le_div_iff_mul_le lp).mpr (by omega)
  have sl:s<deficit a b c/L a b+2:=(Nat.div_lt_iff_lt_mul lp).mpr
    (by nlinarith only [orig,show 60≤L a b by omega])
  have space:4*((s+4)*(s+4))≤b:=
    (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (by omega))).trans wide
  have eq:expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have x:=(rawVolume (by omega) ab (show L a b≤c by omega)).1
  have price:c*deficit a b c≤expected a b c*L a b:=by nlinarith only [x,congrArg (fun t=>c*t) eq]
  have fit:=size739 ha ab ll cc lo eq price
  have supply:=alloc739 ha ab ll hs fit space lo (by omega)
  have receipt:=works739 ha ab ll cc hs fit space (by omega) lo high eq price
  exact Bank29.apply89 (j:=s+2) st ⟨by omega,by omega,supply,.inr receipt⟩
#print axioms edge739
end RectangularH3.Upper.Ridge
