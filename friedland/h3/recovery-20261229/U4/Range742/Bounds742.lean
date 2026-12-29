import Seam741
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 Backwards107.YearEnd CrossRange
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 140000
variable {a b c e s l r : ℕ}

theorem low742 (ha:48≤a) (ab:a≤b) (ll:l+2=a+b) (hc:c≤2*l) (hs:8≤s)
    (high:e<(s+1)*l) (upper:a*b*l<(e+1)*(l+c)) (old:b<440 ∨ b<9*a) :
    b<4*((s+5)*(s+5)) := by
  have hl:0<l:=by omega
  have ar:a<6*(s+1):=by
    by_contra! h
    have z:=Nat.mul_le_mul h (show l≤2*b by omega)
    have p:=Nat.mul_le_mul (show e+1≤(s+1)*l by omega) (show l+c≤3*l by omega)
    have w:=Nat.mul_le_mul_right l (show 3*(s+1)*l≤a*b by nlinarith only [z])
    nlinarith only [p,w,upper]
  have cost:54*(s+1)≤4*((s+5)*(s+5)):=by
    nlinarith only [Nat.mul_le_mul_left s hs,hs]
  omega

theorem short742 (ab:a≤b) (ll:l+2=a+b) (ha:48≤a) (hs:8≤s)
    (da:a<21*(s+1)) (rate:a*b<(s+3)^2*l)
    (eq:r+e=a*b) (price:c*e≤r*l) (low:s*l≤e) : c<22*l := by
  have lt:a*b<23*s*l:=by
    rcases le_or_gt s 10 with h|h
    · have t:(s+3)^2≤23*s:=by nlinarith only [hs,h,Nat.mul_le_mul_left s h]
      exact rate.trans_le ((Nat.mul_le_mul_right l t).trans (by omega))
    exact Nat.mul_lt_mul_of_lt_of_le (by omega : a<23*s) (by omega : b≤l) (by omega)
  by_contra! u
  have y:=Nat.mul_le_mul u low
  have f:=Nat.mul_lt_mul_of_pos_right lt (by omega : 0<l)
  nlinarith only [price,y,f,Nat.mul_le_mul_right l low,congrArg (fun t=>t*l) eq]

def lowerBox742 (a b c : ℕ) := a≤134 ∧ b≤1205 ∧ c≤2620 ∧ (b<440 ∨ b<9*a)
def box742 (a b c : ℕ) : Prop :=
  let l:=L a b
  let e:=deficit a b c
  let s:=e/l
  box736 a b c ∧ b<4*((s+5)*(s+5)) ∧ c<22*l ∧
    a*b<(s+3)^2*l ∧ l+32≤c ∧
    ((b<4*a ∧ l+42≤c) ∨ (4*a≤b ∧ 14≤2*(expected a b c/a)-b)) ∧
    (c+54≤2*l → lowerBox742 a b c) ∧ ¬Broad331.solved a b c

theorem pin742 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (big:8*L a b<deficit a b c) (miss:¬ GridSpan a b c (expected a b c)) : box742 a b c := by
  let s:=deficit a b c/L a b
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have lp:0<L a b:=by omega
  have hs:8≤s:=(Nat.le_div_iff_mul_le lp).mpr big.le
  have lo : s*L a b≤deficit a b c:=Nat.div_mul_le_self _ _
  have hi : deficit a b c<(s+1)*L a b:=(Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  have eq:expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  obtain ⟨x,y⟩:=rawVolume (by omega) ab (show L a b≤c by omega)
  have price:c*deficit a b c≤expected a b c*L a b:=by nlinarith only [x,congrArg (fun t=>c*t) eq]
  have upper:a*b*L a b<(deficit a b c+1)*(L a b+c):=by
    nlinarith only [y,congrArg (fun t=>t*(L a b+c)) eq]
  have base:=pin736 st ha edge big miss
  have rate:a*b<(s+3)^2*L a b:=by
    by_contra! h
    exact miss (actualGridTest62 st ha (by omega) (by omega) (.inl (.inr (.inr (.inl h)))))
  have small:¬Broad331.solved a b c:=fun h=>miss (Broad331.solvedGrid ha ab edge h)
  refine ⟨base,?_,short742 ab ll ha hs base.2.1 rate eq price lo,rate,?_,?_,?_,small⟩
  · rcases le_total (2*L a b) (c+54) with h|h
    · exact lt_of_not_ge (fun v=>miss (edge739 st ha h big v))
    exact low742 ha ab ll (by omega) hs hi upper (Broad331.old741 ha ab edge h miss)
  · exact Nat.le_of_not_gt (fun h=>small (.inl (by omega)))
  · by_cases z:b<4*a
    · exact .inl ⟨z,Nat.le_of_not_gt (fun h=>small (.inr (.inl ⟨z,by omega⟩)))⟩
    exact .inr ⟨by omega,Nat.le_of_not_gt (fun h=>small (.inr (.inr (.inl ⟨by omega,h⟩))))⟩
  intro h
  have old:=Broad331.old741 ha ab edge h miss
  obtain ⟨u,v,w,_⟩:=Broad331.reduceLower h old small
  exact ⟨u,v,w,old⟩

def only742 (P : Scope) : Scope := fun a b c => P a b c ∧ box742 a b c
theorem reduced742 (P : Scope) : RootPortFourth198 P ↔ RootPortFourth198 (only742 P) := by
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w
  apply (reduced736 P).mpr
  intro a b c st p lo gap ha nh hard
  by_contra bad
  exact bad (w st ⟨⟨p.1.1,pin742 st ha lo p.1.2.1 bad⟩,p.2⟩ lo gap ha nh hard)

theorem official742 : RootPortFourth198 (fun a b c => ¬box742 a b c) := by
  apply (reduced742 _).mpr
  intro a b c _ p
  exact (p.1.1 p.1.2).elim
#print axioms pin742
#print axioms reduced742
#print axioms official742
end RectangularH3.Upper.Ridge
