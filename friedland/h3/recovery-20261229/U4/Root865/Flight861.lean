import Fund859
import Pay860
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange Mini.Flight
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 158000
variable {a b j e x y l c : ℕ}

structure Path861 (a b c l e:ℕ) : Prop where
  ha : 48≤a
  ab : a≤b
  ll : L a b=l
  ee : deficit a b c=e
  lp : 107≤l
  big : 8*l<e
  hi : e<12*l
  cc : 3*l≤2*c
  eq : expected a b c+e=a*b
  price : c*e≤expected a b c*l
  top : c=(a*b-e)*l/e

theorem limits861 (v:Path861 a b c l e) (le:x≤e) (ge:e≤y) (xp:0<x) :
    (a*b-y)*l/y≤c ∧ c≤(a*b-x)*l/x ∧ 3*e≤2*expected a b c := by
  have z:=v.top
  have mon {p q:ℕ} (pq:p≤q) (pp:0<p) : (a*b-q)*l/q≤(a*b-p)*l/p:=by
    apply (Nat.le_div_iff_mul_le pp).mpr
    exact (Nat.mul_le_mul_left _ pq).trans ((Nat.div_mul_le_self _ _).trans
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left pq _)))
  refine ⟨(mon ge (by omega)).trans_eq z.symm,z.trans_le (mon le xp),?_⟩
  have lp:=v.lp
  apply Nat.le_of_mul_le_mul_right _ (show 0<l by omega)
  nlinarith only [v.price,Nat.mul_le_mul_right e v.cc]

theorem quick861 (v:Path861 a b c l e) (le:x≤e) (ge:e≤y) (xp:0<x)
    (ok:quick a b l x y j=true) : GridSpan a b c (expected a b c) := by
  simp only [quick,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hj,jt⟩,p⟩,f⟩:=ok
  obtain ⟨tc,_,room⟩:=limits861 v le ge xp
  obtain ⟨pay,small⟩:=bill860 v.lp v.big v.hi ge v.cc tc hj jt v.price p
  have fit:=funded859 v.ha (v.ha.trans v.ab) hj jt le ge f
  have ll:=v.ll
  have ee:=v.ee
  rw [←ll,←ee] at pay small
  rw [←ee] at fit
  have lp:=v.lp
  have cc:=v.cc
  have big:=v.big
  have ha:=v.ha
  exact plan705 (j:=j) (by omega) v.ab (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) fit pay small

theorem alt861 (v:Path861 a b c l e) (le:x≤e) (ge:e≤y) (xp:0<x)
    (ok:alt a b l x y j=true) : GridSpan a b c (expected a b c) := by
  simp only [alt,Bool.and_eq_true,decide_eq_true_eq,scan815] at ok
  obtain ⟨⟨⟨hj,jt,mass,jl,main,major⟩,f⟩,test⟩:=ok
  obtain ⟨tc,ct,room⟩:=limits861 v le ge xp
  have fit:=funded859 v.ha (v.ha.trans v.ab) hj jt le ge f
  have lp:=v.lp
  have cc:=v.cc
  have big:=v.big
  have ha:=v.ha
  have eq:=v.eq
  have ll:=v.ll
  have ee:=v.ee
  have m:=slope860 (l:=l) (h:=1) (k:=(j+1)*l) (by omega) (by omega) ge (by rw [one_mul];exact main)
  rw [one_mul] at m
  have minor:l*l≤(e-l)*(c-l):=by
    have z:=Nat.mul_le_mul (show 2*l≤e-l by omega) (show l≤2*(c-l) by omega)
    nlinarith only [z]
  have pay:pay700 l e c j := ⟨by rw [show l-(j+1)+1=l-j by omega];omega,by omega,m,
    major.trans (Nat.mul_le_mul (Nat.sub_le_sub_left ge (j*l)) (Nat.sub_le_sub_right tc l)),minor⟩
  have pr:=v.price
  rw [←ll,←ee] at pay pr
  rw [←ll] at test ct
  rw [←ee] at fit
  exact interval806 (j:=j) ct (show a*b-y≤expected a b c by omega) (show deficit a b c≤y by omega)
    (by omega) (by have:=v.ab;omega) (by have:=v.ab;omega) pr (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) fit pay test

theorem fake861 (v:Path861 a b c l e) (ok:fake a b l e=true) : GridSpan a b c (expected a b c) := by
  have ll:=v.ll
  have ee:=v.ee
  have eq:=v.eq
  have cc:=v.cc
  have lp:=v.lp
  have big:=v.big
  have ha:=v.ha
  have ab:=v.ab
  have z:l+2=a+b:=by unfold L at ll;omega
  simp only [fake,decide_eq_true_eq,←v.top] at ok
  rcases ok with fail|high|y|k
  · have w:=(rawVolume (by omega) ab (show L a b≤c by omega)).2
    rw [ll] at w
    exfalso
    nlinarith only [w,fail,congrArg (fun t=>t*(l+c)) eq]
  · have h:8≤e/l:=(Nat.le_div_iff_mul_le (by omega:0<l)).mpr big.le
    apply gridAt ha ab (by omega) (show 3≤e/l+1 by omega) (by omega)
    rw [ll,ee,mul_comm]
    exact ((Nat.div_lt_iff_lt_mul (by omega:0<l)).mp (Nat.lt_succ_self _)).le
  · apply doneGrid ha ab (by omega)
    unfold done;rw [ll,ee]
    exact ⟨cc,.inl y⟩
  apply doneGrid ha ab (by omega)
  unfold done;rw [ll,ee]
  exact ⟨cc,.inr (.inl k)⟩

theorem good861 (v:Path861 a b c l e) (le:x≤e) (ge:e≤y) (xp:0<x)
    (ok:Mini.Flight.good a b l x y=true) : GridSpan a b c (expected a b c) := by
  simp only [Mini.Flight.good,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with (((⟨xy,h⟩|h)|h)|h)|⟨_,(h|h)|h⟩
  · rw [show y=e by omega] at h
    exact fake861 v h
  all_goals first | exact quick861 v le ge xp h | exact alt861 v le ge xp h

theorem walk861 (v:Path861 a b c l e) (le:x≤e) (ge:e≤y) (xp:0<x) (t:ℕ)
    (ok:walk t a b l x y=true) : GridSpan a b c (expected a b c) := by
  induction t generalizing x y with
  | zero => exact good861 v le ge xp ok
  | succ t ih =>
    rw [walk,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    rcases ok with h|⟨⟨_,h⟩,p⟩
    · exact good861 v le ge xp h
    rcases le_or_gt e ((x+y)/2) with u|u
    · exact ih le u xp h
    exact ih u ge (by omega) p
#print axioms walk861
end RectangularH3.Upper.Ridge.Fine
