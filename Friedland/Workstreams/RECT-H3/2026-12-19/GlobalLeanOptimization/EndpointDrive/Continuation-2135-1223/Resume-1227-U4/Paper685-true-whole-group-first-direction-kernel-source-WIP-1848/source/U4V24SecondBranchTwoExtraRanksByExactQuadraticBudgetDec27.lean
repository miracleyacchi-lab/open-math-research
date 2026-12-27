import U4V24FirstBranchTwoExtraRanksAndBothAxesUniformBoundsDec27
namespace RectangularH3.PaperPencil
set_option maxHeartbeats 400000
/-- Exact h(a+b−h) rank-chart budget for the second original branch, even
with h=2G+2 rather than 2G. We keep the precise unrounded E/r volume. -/
theorem v24_second_branch_two_more_original_contraction_ranks_fit_the_sharp_projective_chart_dec27
    {a b L E r : ℕ} (a4:4≤a)(ab:a≤b)(ell:L=a+b-2)
    (large:110*L≤E)(sq:11*L*L*L≤4*E*E)
    (er:E≤r)(total:E+r=a*b) :
    let G:=E/(2*L)
    let h:=2*G+2
    h≤a ∧ h≤b ∧ h*(a+b-h)≤r := by
  let G:=E/(2*L)
  let h:=2*G+2
  have lp:0<L:=by omega
  have dl:0<2*L:=by omega
  have gg:55≤G:=(Nat.le_div_iff_mul_le dl).mpr (by omega)
  have p:2*G*L≤E:=by
    change 2*(E/(2*L))*L≤E
    calc 2*(E/(2*L))*L=(E/(2*L))*(2*L):=by ring
         _≤E:=Nat.div_mul_le_self _ _
  have hbnd:h*L≤E+2*L:=by
    have eq:h*L=2*G*L+2*L:=by unfold h;ring
    rw [eq]
    exact Nat.add_le_add_right p _
  have ha:h≤a:=v24_both_branches_stronger_rank_index_is_still_within_the_native_axes_dec27 a4 ab ell er total p
  have hb:h≤b:=ha.trans ab
  have high:E<h*L:=by
    have t : G<G+1:=Nat.lt_succ_self _
    have z := (Nat.div_lt_iff_lt_mul dl).mp t
    change E<(G+1)*(2*L) at z
    have eq:(G+1)*(2*L)=h*L:=by unfold h;ring
    exact eq ▸ z
  have sqle : E*E≤(h*L)*(h*L):=Nat.mul_le_mul high.le high.le
  have cross : (11*L)*(L*L)≤(4*h*h)*(L*L) := by
    calc (11*L)*(L*L) =11*L*L*L:=by ring
         _≤4*E*E:=sq
         _=4*(E*E):=by ring
         _≤4*((h*L)*(h*L)):=Nat.mul_le_mul_left 4 sqle
         _=(4*h*h)*(L*L):=by ring
  have sh:11*L≤4*h*h:=Nat.le_of_mul_le_mul_right cross (Nat.mul_pos lp lp)
  have h8:8≤h:=by unfold h;omega
  have hsq:8*h≤h*h:=Nat.mul_le_mul_right h h8
  have cost:2*L+2*h≤h*h:=by
    rw [Nat.mul_assoc] at sh
    omega
  have lh:h≤a+b:=by omega
  have sum:a+b-h+h=a+b:=Nat.sub_add_cancel lh
  have mul := congrArg (fun t:ℕ=>h*t) sum
  rw [Nat.mul_add] at mul
  have ax:a+b=L+2:=by omega
  rw [ax,Nat.mul_add,Nat.mul_comm h 2] at mul
  refine ⟨ha,hb,?_⟩
  omega

#print axioms v24_second_branch_two_more_original_contraction_ranks_fit_the_sharp_projective_chart_dec27
end RectangularH3.PaperPencil
