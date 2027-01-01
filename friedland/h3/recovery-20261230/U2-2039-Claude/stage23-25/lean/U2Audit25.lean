import U2Stage24

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

/-- Purely numerical consequences, with the actual support and subset
    rank requirements removed. No implication from these data to a
    failure of GridSpan is claimed or used. -/
def scalar25 (b c p₀ w p : ℕ) : Prop :=
  let E:=deficit 8 b c
  let r:=expected 8 b c
  let t:=3*b-E
  let l:=L 8 b
  let D:=1+r*w-c*p
  p₀≤c ∧ c+14+t<p ∧ 5*b+73+6*t<3*p ∧ 4*b+72+5*t<6*w ∧
    w<l ∧ w≤p ∧ p≤E ∧ D+(p-w)*(l-w)≤w*(E-p) ∧ D+5*(l-w)*(p-w)≤p*(E-p)

theorem scalar_of_gap {b c : ℕ} (h : gap24 b c) :
    ∃ p₀ w p, scalar25 b c p₀ w p := by
  obtain ⟨_,p₀,w,p,_,_,rest⟩:=h
  exact ⟨p₀,w,p,rest⟩

/-- For every n ≥ 15 both the ceiling and the right endpoint are exact.
    The four relevant slacks are 140n+34, 20n-17, and 40n-36
    together with the upper bound on c in Strict. -/
theorem format25 {n:ℕ} (big:15≤n) :
    Strict 8 (60*n) (100*n+11) ∧ expected 8 (60*n) (100*n+11)=300*n+2 ∧
    deficit 8 (60*n) (100*n+11)=180*n-2 ∧
    100*n+11=smallRankHigh0225 8 (60*n) (expected 8 (60*n) (100*n+11)) ∧
    central21 8 (60*n) (100*n+11) := by
  have eq : expected 8 (60*n) (100*n+11)=300*n+2 := by
    unfold expected
    rw [Nat.ceilDiv_eq_add_pred_div,show 8+60*n+(100*n+11)-2=160*n+17 by omega]
    apply Nat.div_eq_of_lt_le
    · nlinarith only [big,Nat.sub_add_cancel (show 1≤8*(60*n)*(100*n+11)+(160*n+17) by omega)]
    · nlinarith only [big,Nat.sub_add_cancel (show 1≤8*(60*n)*(100*n+11)+(160*n+17) by omega)]
  have ef : deficit 8 (60*n) (100*n+11)=180*n-2 := by unfold deficit;omega
  have f : L 8 (60*n)=60*n+6 := by unfold L;omega
  have tr : 100*n+11<Upper 8 (60*n) := by unfold Upper;omega
  refine ⟨⟨by decide,by omega,by omega,tr⟩,eq,ef,?_,?_⟩
  · unfold smallRankHigh0225
    rw [eq,f,show 8*(60*n)-(300*n+2)=180*n-2 by omega]
    have ratio : (300*n+2)*(60*n+6)/(180*n-2)=100*n+11 := by
      apply Nat.div_eq_of_lt_le <;> zify [show 2≤180*n by omega] at big ⊢ <;> nlinarith only [big]
    rw [ratio,min_eq_right (by omega)]
  · unfold central21 central
    omega

theorem inequalities25 {n:ℕ} (big:15≤n) :
    scalar25 (60*n) (100*n+11) (100*n+11) (48*n) (132*n) ∧
    (1+expected 8 (60*n) (100*n+11)*(48*n)-(100*n+11)*(100*n+11)) ≤
      (100*n+11)*(deficit 8 (60*n) (100*n+11)-L 8 (60*n)-((100*n+11)-48*n)) := by
  obtain ⟨_,rr,ee,_⟩:=format25 big
  have ff : L 8 (60*n)=60*n+6 := by unfold L;omega
  unfold scalar25
  dsimp only
  rw [rr,ee,ff]
  have D : (100*n+11)*(132*n)≤1+(300*n+2)*(48*n) := by
    nlinarith only [big,Nat.mul_le_mul_right n big]
  have D₀ : (100*n+11)*(100*n+11)≤1+(300*n+2)*(48*n) := by
    nlinarith only [big,Nat.mul_le_mul_right n big]
  refine ⟨⟨le_rfl,by omega,by omega,by omega,by omega,by omega,by omega,?_,?_⟩,?_⟩
  all_goals
    have weight:= Nat.mul_le_mul_right n big
    zify [D,D₀,show 48*n≤132*n by omega, show 48*n≤60*n+6 by omega,
      show 2≤180*n by omega, show 132*n≤180*n-2 by omega,
      show 48*n≤100*n+11 by omega, show 60*n+6≤180*n-2 by omega,
      show 100*n+11-48*n≤180*n-2-(60*n+6) by omega] at weight big ⊢
    nlinarith only [big,weight]

/-- The scalar conditions alone cannot exclude all formats at a=8.
    This is not a claim about membership in base or any geometric incidence. -/
theorem arbitrarilyLarge25 (B:ℕ) :
    ∃ b c p₀ w p, B≤b ∧ Strict 8 b c ∧ c=smallRankHigh0225 8 b (expected 8 b c) ∧
      central21 8 b c ∧ 14*b<5*deficit 8 b c ∧ 3*b-deficit 8 b c=2 ∧ scalar25 b c p₀ w p := by
  let n:=B+15
  have big:15≤n:=by unfold n;omega
  obtain ⟨st,_,ef,en,ce⟩:=format25 big
  exact ⟨60*n,100*n+11,100*n+11,48*n,132*n,by unfold n;omega,st,en,ce,by omega,by omega,
    (inequalities25 big).1⟩
#print axioms scalar_of_gap
#print axioms format25
#print axioms inequalities25
#print axioms arbitrarilyLarge25
#check target24
#print axioms target24
end RectangularH3.U2Jan
