import Fund955
import FC956
namespace RectangularH3.Upper.Ridge.FC
open Move Link Backwards107 Backwards107.YearEnd CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 165000
set_option exponentiation.threshold 32000000
variable {a b c r l x y e j d u z : ℕ}
open FCCheck

structure Need (a b c : ℕ) : Prop where
  minA : 25≤a
  maxA : a≤47
  wide : 4*a≤b
  maxB : b<440
  strict : Strict a b c
  low : L a b+28≤c
  deficitBound : 3*b<deficit a b c
  maxR : expected a b c≤13070
  top : c=smallRankHigh0225 a b (expected a b c)
  mid : 14≤2*(expected a b c/a)-b
  outer : 10*a≤b → c+6≤2*L a b
  hard : CurrentP71.hard a b c (expected a b c)
  shared : ¬Checked42.sharedPay a b c
  physical : ¬Checked48.physical a b c
  bad : ¬GridSpan a b c (expected a b c)

theorem facts (h:Need a b c) :
    expected a b c+deficit a b c=a*b ∧
    2*L a b≤deficit a b c ∧
    c*deficit a b c≤expected a b c*L a b ∧
    deficit a b c*(c+L a b)≤a*b*L a b ∧
    a*b*L a b<(deficit a b c+1)*(c+L a b) ∧
    deficit a b c=a*b*L a b/(c+L a b) := by
  have ha:=h.minA
  have hb:=h.wide
  have lo:=h.low
  have he:=h.deficitBound
  have ll:L a b+2=a+b:=by unfold L;omega
  have big:2*L a b≤deficit a b c:=by omega
  have eq:expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  obtain ⟨p,q⟩:=rawVolume (by omega : 19≤a) (by omega : a≤b) (show L a b≤c by omega)
  have cost:c*deficit a b c≤expected a b c*L a b:=by
    nlinarith only [p,congrArg (fun z=>z*c) eq]
  have bot:deficit a b c*(c+L a b)≤a*b*L a b:=by
    nlinarith only [cost,congrArg (fun z=>z*L a b) eq]
  have top:a*b*L a b<(deficit a b c+1)*(c+L a b):=by
    nlinarith only [q,congrArg (fun z=>z*(c+L a b)) eq]
  have pos:0<c+L a b:=by omega
  exact ⟨eq,big,cost,bot,top,le_antisymm ((Nat.le_div_iff_mul_le pos).mpr bot)
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr top))⟩

theorem rising (_hl:0<l) (he:2*l≤e) (hy:e≤y)
    (ok:2*(y*y)≤(j+1)*(y-l)*(2*l-(2*j+3))) (width:10*j+15≤2*l) :
    2*(e*e)+(j+1)*(e-l)*(2*j+3)≤(j+1)*(e-l)*(2*l) := by
  have a:=Nat.mul_le_mul_right (e-l) ok
  have z:0≤(y:ℤ)*e-(y+e:ℤ)*l:=by
    have x:=Nat.mul_le_mul_left y he
    have t:=Nat.mul_le_mul_right l hy
    zify at x t
    linarith
  have m:=mul_nonneg (show 0≤(y:ℤ)-e by omega) z
  apply Nat.le_of_mul_le_mul_right _ (show 0<y-l by omega)
  zify [show 2*j+3≤2*l by omega,show l≤e by omega,show l≤y by omega] at a ⊢
  linarith only [a,m]

theorem charge957 (ha:25≤a) (hb:4*a≤b) (ll:l+2=a+b)
    (he:2*l≤e) (lo:x≤e) (hi:e≤y) (low:u≤c)
    (hk:2≤j) (width:10*j+15≤2*l) (fund:y≤(j+1)*(l-j))
    (pay:l*l≤(j*l-y)*(u-l)) (base:l*l≤(x-l)*(u-l))
    (rate:2*(y*y)≤(j+1)*(y-l)*(2*l-(2*j+3)))
    (top:(5*y-25*l)*(y*(2*j-1))+32*(x*l)*l≤32*(u*(x-l))*l)
    (cost:c*e≤r*l) : pay700 l e c j ∧ screen705 l e c r j := by
  have lp:0<l*l:=by exact Nat.mul_pos (by omega) (by omega)
  have xl:l<x:=by by_contra! t;rw [Nat.sub_eq_zero_of_le t,zero_mul] at base;omega
  have ul:l<u:=by by_contra! t;rw [Nat.sub_eq_zero_of_le t,mul_zero] at base;omega
  have jh:y<j*l:=by by_contra! t;rw [Nat.sub_eq_zero_of_le t,zero_mul] at pay;omega
  have paid:=rising (by omega : 0<l) (by omega : 2*l≤e) hi rate width
  have a:=Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 5 hi) (25*l))
    (Nat.mul_le_mul_right (2*j-1) hi)
  have p:u*(x-l)+e*l≤c*(e-l)+x*l:=by
    have z:=Nat.mul_le_mul_right (x-l) low
    have z':=Nat.mul_le_mul_left (c-l) lo
    zify [show l≤c by omega,show l≤e by omega,show l≤x by omega] at z z' ⊢
    linarith
  have lim:=Nat.mul_le_mul_right l p
  refine ⟨⟨?_,by omega,?_,pay.trans (Nat.mul_le_mul (Nat.sub_le_sub_left hi _) (Nat.sub_le_sub_right low _)),
    base.trans (Nat.mul_le_mul (Nat.sub_le_sub_right lo _) (Nat.sub_le_sub_right low _))⟩,
    screen952 (by omega) (by omega) (by omega) cost hk width paid ?_⟩
  · rw [show l-(j+1)+1=l-j by omega]; exact hi.trans fund
  · nlinarith only [paid,Nat.zero_le ((j+1)*(e-l)*(2*j+3))]
  nlinarith only [a,lim,top]

theorem rejectBill (h:Need a b c) (lo:x≤deficit a b c)
    (hi:deficit a b c≤y) (pay:bill a b x y j=true) (supply:feas a b x j=true ∨ fan a b x j=true) :
    False := by
  have ha:=h.minA
  have hb:=h.wide
  have ll:L a b+2=a+b:=by unfold L;omega
  have edge:=h.low
  obtain ⟨eq,big,cost,_,cap,_⟩:=facts h
  have bound:a*b*L a b/(y+1)+1≤c+L a b := (Nat.div_lt_iff_lt_mul (by omega:0<y+1)).mpr
    (by rw [Nat.mul_comm (c+L a b)]; exact cap.trans_le (Nat.mul_le_mul_right (c+L a b) (Nat.succ_le_succ hi)))
  have u:a*b*L a b/(y+1)+1-L a b≤c:=by omega
  unfold bill at pay
  dsimp only at pay
  obtain ⟨hj,ka,fixed,width,room,fund,buy,base,rate,top⟩:=of_decide_eq_true pay
  obtain ⟨p,s⟩:=charge957 ha hb ll big lo hi u hj width fund buy base rate top cost
  have rr:expected a b c≤a*b:=by omega
  have ab:a≤b:=by omega
  have room':deficit a b c+(j+2)≤expected a b c:=by omega
  have len:2*(j+1)-3+j≤L a b:=by omega
  apply h.bad
  rcases supply with v|v
  · let mark:=Fin.castLEEmb (show j+1≤expected a b c by omega)
    have z:=monotoneFeas (by omega:0<b) lo hi fixed v
    exact cuts705 (by omega) ab (by omega) big hj ka len room' mark
      (Bank29.real89 (by omega) ka ab rr z mark _) p s
  exact plan705 (by omega) ab (by omega) big hj ka len room'
    (fund954 (by omega) hj ka lo hi fixed v) p s

theorem singleBill (h:Need a b c) (ok:upperStep a b (deficit a b c) (deficit a b c) j=true)
    (hj:j≠0) : False := by
  simp only [upperStep,if_neg hj,Bool.and_eq_true,Bool.or_eq_true] at ok
  exact rejectBill h le_rfl le_rfl ok.1 ok.2

theorem upperSound {t n code:ℕ} (h:Need a b c) (wide:t<c)
    (hx:0<x) (lo:x≤deficit a b c) (ok:FCCheck.upper a b t n x code=true) : False := by
  obtain ⟨_,_,_,p,q,_⟩:=facts h
  have ll:L a b+2=a+b:=by unfold L;have:=h.minA;omega
  induction n generalizing x code with
  | zero =>
    have z:a*b*L a b<x*(t+1+L a b):=of_decide_eq_true ok
    exact (not_lt_of_ge ((Nat.mul_le_mul lo (Nat.add_le_add_right wide _)).trans p)) z
  | succ n ih =>
    rw [FCCheck.upper,Bool.and_eq_true] at ok
    by_cases high:code%32768<deficit a b c
    · exact ih (Nat.succ_pos (code%32768)) high ok.2
    have step:=ok.1
    unfold upperStep at step
    dsimp only at step
    split at step
    · have v:a*b*L a b/x≤a*b*L a b/(code%32768+1):=of_decide_eq_true step
      have v1:c+L a b≤a*b*L a b/x:=(Nat.le_div_iff_mul_le (by omega:0<x)).mpr
        (by rw [Nat.mul_comm];exact (Nat.mul_le_mul_right _ lo).trans p)
      have v2:a*b*L a b/(code%32768+1)<c+L a b:=
        (Nat.div_lt_iff_lt_mul (by omega:0<code%32768+1)).mpr (by
          rw [Nat.mul_comm (c+L a b)]; exact q.trans_le (Nat.mul_le_mul_right (c+L a b) (Nat.succ_le_succ (not_lt.mp high))))
      omega
    · simp only [Bool.and_eq_true,Bool.or_eq_true] at step
      exact rejectBill h lo (by omega) step.1 step.2
#print axioms charge957
#print axioms upperSound
end RectangularH3.Upper.Ridge.FC
