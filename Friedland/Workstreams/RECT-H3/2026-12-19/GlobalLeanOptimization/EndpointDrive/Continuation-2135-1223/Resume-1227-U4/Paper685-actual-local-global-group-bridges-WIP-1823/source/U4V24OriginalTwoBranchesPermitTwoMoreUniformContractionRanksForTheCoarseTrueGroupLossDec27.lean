import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3.PaperPencil

/-- Both original theorem 6.85 numeric branches allow the slightly stronger
rank exclusion used by the all-or-nothing group loss argument. None of
these arithmetic statements alone asserts a physical GridSpan. -/
theorem v24_first_branch_two_more_original_contraction_ranks_fit_the_old_product_chart_dec27
    {a b L E r : ℕ} (a4:4≤a)(ab:a≤b)(ell:L=a+b-2)
    (large:60*L≤E)(er:E≤r) :
    let G:=E/(3*L)
    (2*G+2)*(a+b)<r := by
  let G:=E/(3*L)
  have lp:0<L:=by omega
  have gl:0<3*L:=by omega
  have gg:20≤G:=(Nat.le_div_iff_mul_le gl).mpr (by omega)
  have paid:3*G*L≤E:=by
    have h:=Nat.div_mul_le_self E (3*L)
    change G*(3*L)≤E at h
    nlinarith
  have dd:36≤(G-2)*(L-4):=by
    have h1:18≤G-2:=by omega
    have h2:2≤L-4:=by omega
    exact Nat.mul_le_mul h1 h2
  have eq:(G-2)*(L-4)+4*G+2*L=G*L+8:=by
    have h1:G-2+2=G:=Nat.sub_add_cancel (by omega)
    have h2:L-4+4=L:=Nat.sub_add_cancel (by omega)
    have z := congrArg (fun t:ℕ=>t*(L-4)) h1
    have y := congrArg (fun t:ℕ=>G*t) h2
    rw [Nat.add_mul] at z
    rw [Nat.mul_add] at y
    nlinarith
  have sum:a+b=L+2:=by omega
  change (2*G+2)*(a+b)<r
  rw [sum]
  nlinarith

theorem v24_both_branches_stronger_rank_index_is_still_within_the_native_axes_dec27
    {a b L E r G : ℕ} (a4:4≤a)(ab:a≤b)(ell:L=a+b-2)
    (er:E≤r)(total:E+r=a*b)(pay:2*G*L≤E) :
    2*G+2≤a := by
  have lp:0<L:=by omega
  have bl:b≤L:=by omega
  have z1:=Nat.mul_le_mul_left a bl
  have z2:=Nat.mul_le_mul_right L a4
  have cost:(2*G+2)*L≤a*L:=by nlinarith
  exact Nat.le_of_mul_le_mul_right cost lp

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
    have q:=Nat.div_mul_le_self E (2*L)
    change G*(2*L)≤E at q
    nlinarith
  have hbnd:h*L≤E+2*L:=by unfold h;nlinarith
  have ha:h≤a:=v24_both_branches_stronger_rank_index_is_still_within_the_native_axes_dec27 a4 ab ell er total p
  have hb:h≤b:=ha.trans ab
  have high:E<h*L:=by
    have t : G<G+1:=Nat.lt_succ_self _
    have z := (Nat.div_lt_iff_lt_mul dl).mp t
    change E<(G+1)*(2*L) at z
    unfold h;nlinarith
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
  have cost:2*L+2*h≤h*h:=by nlinarith
  have lh:h≤a+b:=by omega
  have sum:a+b-h+h=a+b:=Nat.sub_add_cancel lh
  have mul := congrArg (fun t:ℕ=>h*t) sum
  rw [Nat.mul_add] at mul
  have ax:a+b=L+2:=by omega
  rw [ax,Nat.mul_add] at mul
  refine ⟨ha,hb,?_⟩
  nlinarith

#print axioms v24_first_branch_two_more_original_contraction_ranks_fit_the_old_product_chart_dec27
#print axioms v24_both_branches_stronger_rank_index_is_still_within_the_native_axes_dec27
#print axioms v24_second_branch_two_more_original_contraction_ranks_fit_the_sharp_projective_chart_dec27
end RectangularH3.PaperPencil
