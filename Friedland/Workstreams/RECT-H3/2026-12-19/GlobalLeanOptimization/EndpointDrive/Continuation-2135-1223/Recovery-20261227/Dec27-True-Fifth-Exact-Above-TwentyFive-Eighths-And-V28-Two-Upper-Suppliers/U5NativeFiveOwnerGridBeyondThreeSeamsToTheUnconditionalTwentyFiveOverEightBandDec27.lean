import U5GenuineFifthFiveOwnerGridOnEveryTwoToThreeSeamWithoutWidthOrAxisExceptionDec27
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.PaperPencil
set_option maxHeartbeats 3000000

/-- Extend the integer inequalities for the original five-owner physical frame
past 3L. No hypothesis on a geometric supplier or its feasibility. -/
theorem u5_original_five_owner_test_grid_beyond_three_seams_and_through_twentyfive_eighths_dec27
 {a b c : ℕ} (s:Strict a b c)(ha:13≤a)(ua:a≤24)(hb:65≤b)
 (elo:3*L a b≤deficit a b c)(ehi:8*deficit a b c≤25*L a b) :
 GridSpan a b c (expected a b c) := by
 let l:=L a b
 let r:=expected a b c
 let E:=deficit a b c
 let w:=3*b+2*a-28
 have el:3*l≤E:=elo
 have eh:8*E≤25*l:=ehi
 have ld:l=a+b-2:=rfl
 have wd:w+28=3*b+2*a:=by dsimp only [w];omega
 have lp:0<l:=by omega
 have bp:0<b:=by omega
 have rr:r≤a*b:=(strict_rank_range0143 s).2.le
 have ar:E+r=a*b:=Nat.sub_add_cancel rr
 have mulbase:13*b+65*a≤a*b+845:=by
   have vs:=Nat.mul_le_mul_left (a-13) hb
   have id:=congrArg (fun n:ℕ=>n*b) (show a-13+13=a by omega)
   have other:=congrArg (fun n:ℕ=>65*n) (show a-13+13=a by omega)
   nlinarith only [vs,id,other]
 have rankFee:25*(w+l)+35≤8*(a*b):=by omega
 have starting:25*w+27≤8*(r-1):=by omega
 have lowheight:9*l≤4*w:=by omega
 have rp:0<r:=by omega
 have den:a+b+c-2=l+c:=by omega
 have dp:0<l+c:=by omega
 have raw:(r-1)*(l+c)<a*b*c:=by
   by_contra! bad
   have z:r≤r-1:=by
     change expected a b c≤r-1
     unfold expected
     rw [den]
     apply (ceilDiv_le_iff_le_mul dp).mpr
     rwa [Nat.mul_comm (l+c) (r-1)]
   omega
 have lower:(r-1)*l<c*(E+1):=by
   rw [←ar] at raw
   have id:=congrArg (fun n:ℕ=>n*c) (show r-1+1=r by omega)
   nlinarith only [raw,id]
 have gap:w<c:=by
   have a1:=Nat.mul_le_mul_right l starting
   have a2:=Nat.mul_le_mul_left c eh
   have small:8*w≤27*l:=by omega
   have goal:w*(25*l+8)<c*(25*l+8):=by nlinarith only [lower,a1,a2,small]
   exact Nat.lt_of_mul_lt_mul_right goal
 have budget:c*E≤r*l:=(paper_expected_two_rank_bounds_p60 (a:=a) (b:=b) (c:=c) (by omega) (by omega) (by omega) rr).1
 have twice:2*c≤r:=by
   have zz:=Nat.mul_le_mul_left c (show 2*l≤E by omega)
   have q:(2*c)*l≤r*l:=by nlinarith only [zz,budget]
   exact Nat.le_of_mul_le_mul_right q lp
 have room:c+E≤r:=by omega
 have efee:5*E^2≤23*l*(E-l):=by
   have q1:(0:ℤ)≤(E:ℤ)-3*l:=by exact sub_nonneg.mpr (by exact_mod_cast el)
   have q2:(0:ℤ)≤25*(l:ℤ)-8*E:=by exact sub_nonneg.mpr (by exact_mod_cast eh)
   have z:(61:ℤ)*E≤191*l:=by exact_mod_cast (show 61*E≤191*l by omega)
   have p:=mul_le_mul_of_nonneg_right z (show (0:ℤ)≤l by positivity)
   have z1:(5:ℤ)*(E:ℤ)^2≤23*l*((E:ℤ)-l):=by nlinarith only [mul_nonneg q1 q2,p]
   have z2:(5:ℤ)*(E:ℤ)^2≤23*l*((E-l:ℕ):ℤ):=by rw [Nat.cast_sub (by omega:l≤E)];exact z1
   exact_mod_cast z2
 have strong:E^2≤5*l*(E-l):=by nlinarith only [efee,Nat.zero_le (l*(E-l))]
 have corner:(E+c)*l≤c*E:=by
   have p:=Nat.mul_le_mul_right E (show 2*l≤c by omega)
   have q:=Nat.mul_le_mul_left c (show 2*l≤E by omega)
   nlinarith only [p,q]
 have rough:c*l≤(c-l)*(5*l-E):=by
   have p:=Nat.mul_le_mul_right l (show 8*c≤15*(c-l) by omega)
   have q:=Nat.mul_le_mul_left (c-l) (show 15*l≤8*(5*l-E) by omega)
   nlinarith only [p,q]
 have lastSquare:(c*l-(c-l)*(5*l-E))^2≤4*(c-l)*(r*l-c*E+1)*(5*l-E-l):=by
   rw [Nat.sub_eq_zero_of_le rough];simp
 have bbase:E^2*(b-4)≤5*(b-8)*(E-l)*l:=by
   have x:=Nat.mul_le_mul_right (b-4) efee
   have y:=Nat.mul_le_mul_right ((E-l)*l) (show 23*(b-4)≤25*(b-8) by omega)
   nlinarith only [x,y]
 have coef:2*(a+2)≤l:=by omega
 have alt:2*(a+2)*E+5*(b-8)*l≤(E+c)*l:=by
   have x:=Nat.mul_le_mul_left (l-2*(a+2)) (show 2*l≤E by omega)
   have y:=Nat.mul_le_mul_right l (show 5*(b-8)≤2*(l-2*(a+2))+c by omega)
   have z:=congrArg (fun n:ℕ=>n*E) (Nat.sub_add_cancel coef)
   nlinarith only[x,y,z]
 have test:Bank29.Test a b c r 5:=by
   unfold Bank29.Test
   change 3≤5 ∧ 5≤a ∧ c+E≤r ∧ E+(5+1)≤r ∧ E≤5*(l-5+1) ∧ 0<l ∧ l<E ∧ l<c ∧
      E^2≤5*l*(E-l) ∧ E+l<5*l ∧ (c*l-(c-l)*(5*l-E))^2≤4*(c-l)*(r*l-c*E+1)*(5*l-E-l) ∧ Bank29.Ends E l c 5 (5-1+a-2)
   refine ⟨by decide,by omega,room,by omega,by omega,lp,by omega,by omega,strong,by omega,lastSquare,?_⟩
   unfold Bank29.Ends Bank29.Flat
   rw [show 5-1+a-2=a+2 by omega]
   change a+2+4<l ∧ (E+c)*l≤c*E ∧ E^2*(l-(a+2))≤5*(l-4-(a+2))*(E-l)*l ∧
     (2*(a+2)*E+5*(l-4-(a+2))*l≤(E+c)*l ∨ _)
   rw [show l-(a+2)=b-4 by omega,show l-4-(a+2)=b-8 by omega]
   exact ⟨by omega,corner,bbase,Or.inl alt⟩
 have dos:2≤(E+4)/b+1:=by
   have x:1≤(E+4)/b:=(Nat.le_div_iff_mul_le bp).mpr (by omega)
   omega
 have sev:(E+4)/b+1≤7:=by
   have x:(E+4)/b<7:=(Nat.div_lt_iff_lt_mul bp).mpr (by omega)
   omega
 have reserve:4*((E+4)/b+1)*(a-5)+16≤(b-1)*(a-7):=calc
   _≤28*(a-5)+16:=Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
   _≤64*(a-7):=by omega
   _≤_:=Nat.mul_le_mul_right _ (by omega)
 have feas:=Bank29.u2_u4_five_owner_quota_from_the_literal_balanced_height_and_the_three_native_natural_budgets_dec27 a b E (by omega) dos sev (by omega) reserve
 exact Bank29.apply89 s (j:=4) ⟨by omega,by omega,feas,Or.inl test⟩
#print axioms u5_original_five_owner_test_grid_beyond_three_seams_and_through_twentyfive_eighths_dec27
#check @u5_original_five_owner_test_grid_beyond_three_seams_and_through_twentyfive_eighths_dec27
end RectangularH3.Backwards107.YearEnd
