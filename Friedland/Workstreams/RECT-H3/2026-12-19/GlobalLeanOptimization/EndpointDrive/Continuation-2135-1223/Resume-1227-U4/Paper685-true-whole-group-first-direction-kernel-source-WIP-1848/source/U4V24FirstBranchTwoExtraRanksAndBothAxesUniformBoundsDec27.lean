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

#print axioms v24_first_branch_two_more_original_contraction_ranks_fit_the_old_product_chart_dec27
#print axioms v24_both_branches_stronger_rank_index_is_still_within_the_native_axes_dec27
end RectangularH3.PaperPencil
