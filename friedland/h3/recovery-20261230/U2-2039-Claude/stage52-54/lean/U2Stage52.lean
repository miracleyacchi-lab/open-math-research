import U2Stage51
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
set_option maxRecDepth 50000
section
variable {e l d c r w g D : ℤ}
/-- At E=d²−1, integrality replaces the small missing amount in the
    continuous inequality. This argument has no large-d cutoff. -/
theorem border52 (hd:2≤d) (eq:e=l+d) (sq:e+1=d*d) (ep:0<e)
    (vol:c*e≤r*l) (wide:(d+1)*e≤r) (wl:w<l) (wp:0≤w) (gp:0≤g) (pe:w+g≤e)
    (nn:0≤D) (low:1+r*w≤D+c*(w+g)) (cut:D+(d+1)*(l-w)*g≤(w+g)*(e-(w+g))):False:=by
  let s:ℤ:=(d-1)*g-w
  have sv:s=(d-1)*g-w:=rfl
  have ident:=equation37 (w:=w) (g:=g) (m:=d-1) eq (by rw [sub_add_cancel];exact sq)
  have bound:D≤g*(d+1-g)-s*(e-w):=by
    dsimp only [s]
    nlinarith only [ident,cut]
  by_cases hs:s≤0
  · have h:0≤w*d-l*g:=by
      have prod:=congrArg (fun z=>g*z) sq
      have ev:=congrArg (fun z=>g*z) eq
      nlinarith only [prod,ev,gp,mul_nonpos_of_nonpos_of_nonneg hs (show 0≤d by omega),
        congrArg (fun z=>d*z) sv]
    have force:(d+1)*(w*d-l*g)<D:=by
      apply lt_of_mul_lt_mul_left _ ep.le
      have h₁:=mul_le_mul_of_nonneg_left low ep.le
      have h₂:=mul_le_mul_of_nonneg_right vol (show 0≤w+g by omega)
      have h₃:=mul_le_mul_of_nonneg_right wide h
      nlinarith only [h₁,h₂,h₃,ep,congrArg (fun z=>r*w*z) eq]
    have diff:w*d-l*g=g-d*s:=by
      nlinarith only [congrArg (fun z=>d*z) sv,congrArg (fun z=>g*z) eq,congrArg (fun z=>g*z) sq]
    rw [diff] at force
    nlinarith only [force,bound,congrArg (fun z=>s*z) sq,sq_nonneg g,
      mul_nonpos_of_nonpos_of_nonneg hs wp,mul_nonpos_of_nonpos_of_nonneg hs (show 0≤d by omega),hs]
  have pos:1≤s:=by omega
  have lim:0<e-w:=by omega
  have less:D≤g*(d+1-g)-(e-w):=by
    nlinarith only [bound,mul_le_mul_of_nonneg_right pos lim.le]
  have h:(d-g)^2+s≤1:=by nlinarith only [less,sv,sq,nn]
  have same:d=g:=by
    have z:(d-g)^2=0:=by have :=sq_nonneg (d-g);omega
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
  subst g
  nlinarith only [sv,eq,sq,wl,h]
end
variable {a b c r d e l w p : ℕ}
theorem scalar52 (hd:2≤d) (eq:e=l+d) (sq:e+1=d*d) (vol:c*e≤r*l)
    (wide:(d+1)*e≤r) (wp:w≤p) (pe:p≤e) (wl:w<l)
    (cut:1+r*w-c*p+(d+1)*(l-w)*(p-w)≤p*(e-p)):False:=by
  let D:=1+r*w-c*p
  have low:1+r*w≤D+c*p:=by dsimp [D];omega
  change D+_≤_ at cut
  zify [wp,pe,wl.le] at hd eq sq vol wide wl low cut
  let g:ℤ:=(p:ℤ)-w
  have pg:(p:ℤ)=(w:ℤ)+g:=by dsimp [g];omega
  have z:0≤g:=by dsimp [g];omega
  have le : (p:ℤ)≤e:=by exact_mod_cast pe
  rw [pg] at low cut le
  rw [show (w:ℤ)+g-w=g by ring] at cut
  exact border52 hd eq sq (by omega) vol wide wl (Int.natCast_nonneg w) z le (Int.natCast_nonneg D) low cut
#print axioms border52
#print axioms scalar52
end RectangularH3.U2Jan
