import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace RectangularH3.U2RealRankLineDec27
/-- V24 original (50) alone. M is the ratio r/c, not a new free chart.
The high side is strictly below its true B(p-w) bound for *every real*
p on that side, however close p is to the rank line. -/
theorem the_high_side_of_actual_receiver_fifty_is_strict_for_every_point_above_the_true_rank_line
 {M E L w p B:ℝ}(m:1<M)(w0:0≤w)(ep:p≤E)(cap:E≤M*L)(high:M*w<p)
 (bill:M^2*(L-w)≤B*(M-1)):p*(E-p)<B*(p-w):=by
 let d:=M-1
 have dp:0<d:=by dsimp[d];linarith
 have mp:0<M:=by linarith
 have wM:w≤M*w:=by nlinarith only [mul_nonneg w0 dp,show d=M-1 by rfl]
 have wp:w<p:=wM.trans_lt high
 have lo:d*p≤M*(p-w):=by dsimp[d];nlinarith only [high]
 have spare:E-p<M*(L-w):=by nlinarith only [cap,high]
 have strict:d*(p*(E-p))<d*(B*(p-w)):=calc
  d*(p*(E-p))=d*p*(E-p):=by ring
  _≤(M*(p-w))*(E-p):=mul_le_mul_of_nonneg_right lo (by linarith)
  _<(M*(p-w))*(M*(L-w)):=mul_lt_mul_of_pos_left spare (mul_pos mp (by linarith))
  _=M^2*(L-w)*(p-w):=by ring
  _≤(B*d)*(p-w):=mul_le_mul_of_nonneg_right bill (by linarith)
  _=d*(B*(p-w)):=by ring
 by_contra! bad
 exact (not_lt_of_ge (mul_le_mul_of_nonneg_left bad dp.le)) strict
/-- Below the line, on the increasing half of the true quadratic, its
maximum is already paid by the same line regardless of where the clipped
(49) interval begins or ends. It holds also with equality at the line. -/
theorem the_lower_side_of_actual_receiver_fifty_is_bounded_by_the_true_rank_line_when_the_permitted_physical_slope_is_nonnegative
 {M E L w p B c:ℝ}(w0:0≤w)(m:1≤M)(cap:E≤M*L)(p0:p≤M*w)
 (slope:B+2*(M*w)≤E+c)(bill:M^2*(L-w)≤B*(M-1)):
 p*(E-p)≤c*(M*w-p)+B*(p-w):=by
 let z:=M*w
 have zp:0≤z:=mul_nonneg (by linarith) w0
 have cross:z*(E-z)≤B*(z-w):=calc
  z*(E-z)≤z*(M*L-z):=mul_le_mul_of_nonneg_left (by linarith) zp
  _=(M^2*(L-w))*w:=by dsimp[z];ring
  _≤(B*(M-1))*w:=mul_le_mul_of_nonneg_right bill w0
  _=B*(z-w):=by dsimp[z];ring
 have orig:p≤z:=p0
 have deriv:0≤(z-p)*(E+c-B-z-p):=mul_nonneg (by linarith) (by change B+2*z≤E+c at slope;linarith)
 change p*(E-p)≤c*(z-p)+B*(p-w)
 nlinarith only [deriv,cross]
end RectangularH3.U2RealRankLineDec27
