import U2TheGenuineHighAndLowV24FiftyOnEveryWidthFromOneRealRankLineAndTwoSlopeBoundsWithoutSuppliedWedgeCutsDec27
namespace RectangularH3.U2RealRankLineDec27
/-- s=(r-c)/c. This inequality is over REAL scalars and holds without
hypotheses on a missed quadratic vertex. The right factor is nonpositive
at every low integer p by the one-unit lattice fact below. -/
theorem real_lower_fifty_factors_exactly_into_the_nonnegative_distance_to_the_rank_line_and_the_spare_integer_unit
 {s x w B c E L:ℝ}(pos:0<s)(nx:0≤x)(cap:E≤(1+s)*L)(bill:(1+s)^2*(L-w)≤B*s):
 s*((w+x)*(E-(w+x))-c*(s*w-x)-B*x) ≤ (s*w-x)*(E-c*s-(w-s*x)):=by
 have mul:=mul_le_mul_of_nonneg_right bill nx
 have paid:=mul_nonneg (mul_nonneg nx (show 0≤1+s by linarith)) (sub_nonneg.mpr cap)
 nlinarith only [mul,paid]
/-- No derivative or ad hoc pre-threshold regime: integer x=p−w satisfies
either x<w, so w−s x≥w−x≥1, or x=w and (by x≤sw, s≤1) actually x=sw. -/
theorem all_original_integer_lower_cuts_are_paid_with_one_unit_even_above_the_old_flat_room_without_a_slope_hypothesis
 {s B c E L:ℝ}{p w:ℕ}(sp:0<s)(sl:s≤1)(wp:w≤p)(small:(p:ℝ)≤(1+s)*w)
 (cap:E≤(1+s)*L)(room:E≤c*s+1)(bill:(1+s)^2*(L-w)≤B*s):
 (p:ℝ)*(E-p)≤c*((1+s)*w-p)+B*(p-w):=by
 let n:=p-w
 let x:ℝ:=n
 have x0:0≤x:=Nat.cast_nonneg _
 have idN:w+n=p:=by dsimp[n];omega
 have id:(w:ℝ)+x=p:=by exact_mod_cast idN
 have xline:x≤s*w:=by nlinarith only [id,small]
 have lin:s*w≤(w:ℝ):=by simpa only [one_mul] using mul_le_mul_of_nonneg_right sl (Nat.cast_nonneg w:0≤(w:ℝ))
 have fac: (s*w-x)*(E-c*s-(w-s*x))≤0:=by
  by_cases q:x=s*w
  · rw[q];simp
  · have xx:x<(w:ℝ):=lt_of_lt_of_le (lt_of_le_of_ne xline q) lin
    have wn:n<w:=by exact_mod_cast xx
    have count:(n:ℝ)+1≤w:=by exact_mod_cast (show n+1≤w by omega)
    have sx:s*x≤x:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right sl x0
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xline) (by dsimp[x] at sx ⊢;linarith)
 have full:=real_lower_fifty_factors_exactly_into_the_nonnegative_distance_to_the_rank_line_and_the_spare_integer_unit sp x0 cap bill
 have cancelled:(w+x)*(E-(w+x))-c*(s*w-x)-B*x≤0:=by
  by_contra! fail
  exact (not_lt_of_ge (full.trans fac)) (mul_pos sp fail)
 rw [←id];nlinarith only [cancelled]
end RectangularH3.U2RealRankLineDec27
