import Five980
namespace RectangularH3.Reduction980
open Backwards107 Backwards107.YearEnd Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 125000
variable {a b c r l e d x y q k : ℕ}
theorem volume (ha:4≤a) (ab:a≤b) (he:0<deficit a b c) :
    expected a b c + deficit a b c = a*b ∧
    c*deficit a b c ≤ expected a b c*L a b ∧
    a*b*L a b < (deficit a b c+1)*(c+L a b) := by
  have hl : L a b+2=a+b:=by unfold L;omega
  have h : 0<c+L a b:=by omega
  have id : expected a b c + deficit a b c = a*b := by unfold deficit at *;omega
  have eq : expected a b c = (a*b*c+(c+L a b)-1)/(c+L a b) := by
    rw [expected,Nat.ceilDiv_eq_add_pred_div,show a+b+c-2=c+L a b by omega]
  have g : expected a b c*(c+L a b) ≤ a*b*c+(c+L a b)-1:=by
    rw [eq]; exact Nat.div_mul_le_self _ _
  have u : a*b*c+(c+L a b)-1<(expected a b c+1)*(c+L a b):=by
    exact (Nat.div_lt_iff_lt_mul h).mp (by rw [←eq];omega)
  have v : a*b*c ≤ (expected a b c)*(c+L a b) := by
    rw [add_mul,one_mul] at u
    omega
  refine ⟨id,?_,?_⟩
  · nlinarith only [v,congrArg (fun z=>z*c) id]
  · have m : expected a b c*(c+L a b)<a*b*c+(c+L a b):=by omega
    nlinarith only [m,congrArg (fun z=>z*(c+L a b)) id]

theorem fiveCost (ha:12≤a) (ab:a≤b) (hl:l+2=a+b)
    (he:3*l≤2*e) (be:4*(e+1)≤a*b) (eq:r+e=a*b) (cost:c*e≤r*l) (vol:a*b*l<(e+1)*(c+l)) :
    3*l≤c ∧ (e<2*l→6*b≤c+l) ∧ c+e≤r ∧ e+(5+1)≤r := by
  have x:=Nat.mul_le_mul_right b ha
  have lp:0<l:=by omega
  have lo : 3*l≤c := by
    by_contra! f
    nlinarith only [vol,Nat.mul_le_mul_left (e+1) (show c+l≤4*l by omega),Nat.mul_le_mul_right l be]
  have side (h:e<2*l):6*b≤c+l:=by
    have w:=vol.trans_le (Nat.mul_le_mul_right (c+l) (show e+1≤2*l by omega))
    by_contra! f
    nlinarith only [w,Nat.mul_le_mul_left (2*l) (show c+l≤6*b by omega),Nat.mul_le_mul_right l x]
  have rr : 3*c≤2*r := by
    apply Nat.le_of_mul_le_mul_right _ lp
    nlinarith only [cost,Nat.mul_le_mul_left c he]
  omega

theorem fiveTest (ha:12≤a) (hb:44≤b) (ab:a≤b) (hl:l+2=a+b)
    (he:3*l≤2*(a*b-r)) (be:4*(a*b-r+1)≤a*b) (le3:a*b-r≤3*l) (eq:r+(a*b-r)=a*b)
    (cost:c*(a*b-r)≤r*l) (vol:a*b*l<(a*b-r+1)*(c+l)) :
    Bank29.Test a b c r 5 := by
  let e:=a*b-r
  obtain ⟨low,side,pay,room⟩:=fiveCost ha ab hl he be eq cost vol
  have cap:e≤3*l:=by unfold e;omega
  have q:e^2≤5*l*(e-l):=by
    have v : 3*l ≤2*e:=he
    zify [show l≤e by omega] at cap v ⊢
    nlinarith only [mul_nonneg (show 0≤2*(e:ℤ)-3*l by omega) (show 0≤3*(l:ℤ)-e by omega),sq_nonneg (e:ℤ)]
  have z : c*l≤(c-l)*(5*l-e) := by
    have n:=Nat.mul_le_mul_left (c-l) (show 2*l≤5*l-e by omega)
    exact le_trans (by zify [show l≤c by omega] at low ⊢;nlinarith only [mul_le_mul_of_nonneg_right low (Int.natCast_nonneg l)]) n
  have el:l=L a b:=by unfold L;omega
  subst l
  refine ⟨by omega,by omega,pay,room,?_,by omega,?_,by omega,q,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · rw [Nat.sub_eq_zero_of_le z];simp
  · exact fiveFlat ha hb ab hl he cap low side

theorem wideGrid (s:Strict a b c) (ha:12≤a) (hb:44≤b) 
    (he:3*L a b≤2*deficit a b c) (be:4*(deficit a b c+1)≤a*b) (le3:deficit a b c≤3*L a b) :
    GridSpan a b c (expected a b c) := by
  have hl : L a b+2=a+b:=by unfold L;omega
  have ab:=s.ordered₁
  obtain ⟨eq,pay,cap⟩:=volume (c:=c) s.first ab (by omega)
  apply Bank29.apply89 (j:=4) s
  exact ⟨by omega,by omega,fiveFeasible ha hb (by omega) (by omega),Or.inl (fiveTest ha hb ab hl he be le3 eq pay cap)⟩
theorem fiveGrid (s:Strict a b c) (ha:12≤a) (hb:44≤b)
    (he:3*L a b≤2*deficit a b c) (be:deficit a b c<3*b) :
    GridSpan a b c (expected a b c) := by
  have m:=Nat.mul_le_mul_right b ha
  apply wideGrid s ha hb he (by omega)
  unfold L;omega

theorem highGrid (s:Strict a b c) (ha:16≤a) (hb:44≤b)
    (he:3*L a b≤2*deficit a b c) (be:deficit a b c≤3*L a b) :
    GridSpan a b c (expected a b c) := by
  have cap : 4*(3*L a b+1)≤a*b:=by
    unfold L
    zify [show 2≤a+b by omega]
    nlinarith only [mul_nonneg (show (0:ℤ)≤a-16 by omega) (show (0:ℤ)≤b-44 by omega),
      (show (16:ℤ)≤a by omega),(show (44:ℤ)≤b by omega)]
  exact wideGrid s (by omega) hb he (by omega) be
#print axioms highGrid
#print axioms fiveGrid
end RectangularH3.Reduction980
