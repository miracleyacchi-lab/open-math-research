import U4OriginalExactTwoGeometriesAtEveryActualScopeByOnlyOneCandidateEachDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.V24Central
set_option maxHeartbeats 1200000

/-- Genuine arithmetic obstruction of both original even-grade two-prefix modes.
It is not an obstruction to GridSpan or H3 itself. -/
theorem original_parity_or_slice_whole_geometry_requires_extra_rank_when_L_even_E_odd_dec27
 {a b c r E:ℕ}(er:r+E=a*b)(even:L a b%2=0)(odd:E%2=1)
 (h:(∃ e l h p,Parity a b c r e l h p) ∨ (∃ d p,Slice a b c r d p)) :
 c*(E+1)≤r*L a b:=by
 rcases h with ⟨e,l,v,p,h⟩|⟨d,p,h⟩
 · obtain ⟨hc,ha,ab,pp,pl,room,vol,rank,par,bot,top,cap⟩:=h
   have ee:e%2=0:=par.resolve_left (by omega)
   exact (Nat.mul_le_mul_left c (show E+1≤e by omega)).trans rank
 · let l:=L a b
   let n:=r/c
   let h0:=r%c
   let u:=d*h0/c
   obtain ⟨hc,ab,nn,dd,pn,room,cap,lo,hi⟩:=h
   have cp:0<c:=by omega
   have hc0:h0<c:=Nat.mod_lt r cp
   change l%2=0 at even
   change a*b≤r+l*n+2*u at lo
   change a*b+2*d≤r+l*(n+1)+2*u at hi
   have ln:(l*n)%2=0:=by rw[Nat.mul_mod,even,zero_mul,Nat.zero_mod]
   have lp:(l*(n+1))%2=0:=by rw[Nat.mul_mod,even,zero_mul,Nat.zero_mod]
   have lo1:E+1≤l*n+2*u:=by omega
   have hi1:E+1+2*d≤l*(n+1)+2*u:=by omega
   have sum:c-h0+h0=c:=Nat.sub_add_cancel hc0.le
   have stock:n*c+h0=r:=by unfold n h0;rw[Nat.mul_comm];exact Nat.div_add_mod r c
   have ru:u*c≤d*h0:=Nat.div_mul_le_self (d*h0) c
   have lo2:=Nat.mul_le_mul_right (c-h0) lo1
   have hi2:=Nat.mul_le_mul_right h0 hi1
   have x:=congrArg (fun z:ℕ=>(E+1)*z) sum
   have y:=congrArg (fun z:ℕ=>(l*n+2*u)*z) sum
   have z:=congrArg (fun z:ℕ=>l*z) stock
   change c*(E+1)≤r*l
   nlinarith only [lo2,hi2,x,y,z,ru]
#check @original_parity_or_slice_whole_geometry_requires_extra_rank_when_L_even_E_odd_dec27
#print axioms original_parity_or_slice_whole_geometry_requires_extra_rank_when_L_even_E_odd_dec27
end RectangularH3.V24Central

namespace RectangularH3.Backwards107.YearEnd
theorem either_original_two_prefix_mode_is_impossible_on_the_actual_parity_slack_exception_dec27
 {a b c:ℕ}(s:Strict a b c)
 (even:L a b%2=0)(odd:deficit a b c%2=1)
 (lack:expected a b c*L a b<c*(deficit a b c+1)):
 ¬OriginalU4ExactTwoPhysicalModesDec27 a b c :=by
 intro h
 have er:deficit a b c+expected a b c=a*b:=Nat.sub_add_cancel (strict_rank_range0143 s).2.le
 have req:=V24Central.original_parity_or_slice_whole_geometry_requires_extra_rank_when_L_even_E_odd_dec27
   (by omega:expected a b c+deficit a b c=a*b) even odd
   (original_U4_two_physical_modes_exact_iff_one_choice_each_dec27.mp h)
 omega
#print axioms either_original_two_prefix_mode_is_impossible_on_the_actual_parity_slack_exception_dec27
end RectangularH3.Backwards107.YearEnd
