import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3.U2RealRankLineDec27
/-- (b,d) with a=11, L=b+9, E=L+d, r=11b−E, c=r−E+1.
The recurrence preserves the original critical volume slack of *two*.
It is not a numerical approximation of the limiting quadratic ratio. -/
def originalElevenClipCoordinatesDec27 : ℕ→ℕ×ℕ
 | 0 => (109,17)
 | n+1 =>
   let (b,d):=originalElevenClipCoordinatesDec27 n
   (31*b-8*d-121,4*b-d-13)
theorem every_original_eleven_coordinate_keeps_its_two_units_and_grows_without_bound_dec27(n:ℕ):
 let (b,d):=originalElevenClipCoordinatesDec27 n
 109+n≤b ∧ b≤8*d ∧ 6*d≤b ∧ (b=109 ∧ d=17 ∨ 2000≤b) ∧
 b*b+2*d*d+17*b+26*d+72=8*b*d+2:=by
 induction n with
 | zero=>decide
 | succ n ih=>
   obtain ⟨b,d,e⟩:∃b d,originalElevenClipCoordinatesDec27 n=(b,d):=⟨_,_,Prod.ext rfl rfl⟩
   rw[e] at ih
   obtain ⟨lo,lb,ub,_,eq⟩:=ih
   rw[originalElevenClipCoordinatesDec27,e]
   dsimp only
   let B:=31*b-8*d-121
   let D:=4*b-d-13
   have q:B+8*d+121=31*b:=by dsimp[B];omega
   have t:D+d+13=4*b:=by dsimp[D];omega
   change 109+(n+1)≤B ∧ B≤8*D ∧ 6*D≤B ∧ (B=109 ∧ D=17 ∨ 2000≤B) ∧ _
   refine ⟨by omega,by omega,by omega,Or.inr (by omega),?_⟩
   change B*B+2*D*D+17*B+26*D+72=8*B*D+2
   have ez:((b:ℤ)*b+2*d*d+17*b+26*d+72)=8*b*d+2:=by exact_mod_cast eq
   have Bz:(B:ℤ)=31*b-8*d-121:=by
    have k:((B:ℤ)+8*d+121)=31*b:=by exact_mod_cast q
    linarith
   have Dz:(D:ℤ)=4*b-d-13:=by
    have k:((D:ℤ)+d+13)=4*b:=by exact_mod_cast t
    linarith
   have out:((B:ℤ)*B+2*D*D+17*B+26*D+72)=8*B*D+2:=by
    rw[Bz,Dz];nlinarith only[ez]
   exact_mod_cast out
/-- All arithmetic supplied to the full-owner height-2 bank, without
ever precomputing its cut table. -/
theorem every_large_eleven_in_the_invariant_cone_pays_the_two_weight_bills_of_the_true_low_and_full_supports_dec27
 {b d c r h:ℕ}(bl:2000≤b)(dl:b≤8*d)(du:6*d≤b)
 (cd:c+2*d+17=9*b)(rd:r+d+9=10*b)(hd:h=b+d+8):
 r^2≤10*c*h ∧ r^2*(b-9)≤10*c*h*(b-18):=by
 have r0:(r:ℤ)=10*b-d-9:=by
  have z:(r:ℤ)+d+9=10*b:=by exact_mod_cast rd
  linarith
 have c0:(c:ℤ)=9*b-2*d-17:=by
  have z:(c:ℤ)+2*d+17=9*b:=by exact_mod_cast cd
  linarith
 have h0:(h:ℤ)=b+d+8:=by exact_mod_cast hd
 have pos:(2000:ℤ)≤b:=by exact_mod_cast bl
 have p:(b:ℤ)≤8*d:=by exact_mod_cast dl
 have q:6*(d:ℤ)≤b:=by exact_mod_cast du
 have b0:(0:ℤ)≤b:=by positivity
 have d0:(0:ℤ)≤d:=by positivity
 have a1:=mul_nonneg b0 (sub_nonneg.mpr p)
 have a2:=mul_nonneg d0 (sub_nonneg.mpr q)
 have area:16*(r:ℤ)^2+13*b^2≤16*(10*c*h):=by rw[r0,c0,h0];nlinarith only [a1,a2,q,pos]
 have rle:(r:ℤ)≤10*b:=by rw[r0];linarith
 have rnn:(0:ℤ)≤r:=by positivity
 have r2:=mul_self_le_mul_self rnn rle
 have b2:(0:ℤ)≤(b:ℤ)^2:=sq_nonneg _
 have root:(r:ℤ)^2≤10*c*h:=by nlinarith only [area,b2]
 have joined:((r:ℤ)^2)*(b-9)≤10*c*h*(b-18):=by
   have v:=mul_le_mul_of_nonneg_right area (show 0≤(b:ℤ)-18 by linarith)
   have add:=mul_nonneg b2 (show (0:ℤ)≤13*(b-18)-14400 by linarith)
   nlinarith only[v,add,r2]
 constructor
 · exact_mod_cast root
 · exact_mod_cast (show ((r^2*(b-9):ℕ):ℤ)≤((10*c*h*(b-18):ℕ):ℤ) by
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub (by omega:9≤b),Nat.cast_sub (by omega:18≤b)] using joined)
end RectangularH3.U2RealRankLineDec27
