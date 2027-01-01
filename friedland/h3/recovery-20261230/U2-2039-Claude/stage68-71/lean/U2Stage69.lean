import U2Price68
import U2Stage67
namespace RectangularH3.U2Jan
open Backwards107 Backwards107.YearEnd Reduction980 V24U2 SmallV89
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 60000
variable {a b c r e l w p d:ℕ}

private theorem inside69 (lc:l<c) (lp:0<l)
    (lo:max w ((1+r*w-w*(e+l-w)+(c-l-1))/(c-l))≤p)
    (hi:p≤min e (w*(e+l-w)/l)) : 1+r*w-c*p+p*l≤w*(e+l-w):=by
  let P:=w*(e+l-w)
  have bottom:1+r*w-P+(c-l-1)<(p+1)*(c-l):=
    (Nat.div_lt_iff_lt_mul (show 0<c-l by omega)).mp
      (Nat.lt_succ_of_le ((le_max_right _ _).trans lo))
  have top:p*l≤P:=(Nat.le_div_iff_mul_le lp).mp (hi.trans (min_le_right _ _))
  change 1+r*w-c*p+p*l≤P
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_comm p c] at bottom
  have pl:p*l≤c*p:=by rw [Nat.mul_comm c];exact Nat.mul_le_mul_left p lc.le
  omega

def Short69 (l e:ℕ):Prop:=(58≤l ∧ 5*e≤13*l) ∨ (63≤l ∧ 10*e≤27*l) ∨ 80≤l

theorem allowance69 (size:Short69 l e) (lo:2*l≤e) (hi:e≤3*l) (short:w≤10):
    20*(e-l)*l+e*(e-2*l)*w≤l*l*(l-w):=by
  have q:=Nat.mul_le_mul_left (e*(e-2*l)) short
  have aux (u v m n:ℕ) (pos:0<n) (top:n*e≤u*l)
      (t:n*(e-l)≤v*l) (bot:m+w≤l) (ok:20*v*n+10*u*(u-2*n)≤n*n*m) (en:2*n≤u):
      20*(e-l)*l+e*(e-2*l)*w≤l*l*(l-w):=by
    have ee:n*(e-2*l)≤(u-2*n)*l:=by
      zify [lo,en] at top ⊢
      nlinarith only [top]
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pos pos)
    nlinarith only [Nat.mul_le_mul_right (20*n*l) t,
      Nat.mul_le_mul_left 10 (Nat.mul_le_mul top ee),
      Nat.mul_le_mul_right (n*n) q,Nat.mul_le_mul_right (l*l) ok,
      Nat.mul_le_mul_left (n*n*(l*l)) (show m≤l-w by omega)]
  rcases size with h|h|h
  · apply aux 13 8 48 5 <;> omega
  · apply aux 27 17 53 10 <;> omega
  apply aux 3 2 70 1 <;> omega

theorem clip69 (lp:0<l) (lo:2*l≤e) (hi:e≤3*l) (er:e≤r)
    (left:2*e≤5*l ∨ e*l≤(r-e)*(4*l-e)) (right:e*e≤r*(e-l))
    (budget:c*e≤r*l) (wg:w≤p) (wl:w≤l) (pe:p≤e):
    (1+r*w-c*p+p*l≤w*(e+l-w)→p*(e-p)<1+r*w-c*p+5*(l-w)*(p-w)) ∧
    (20*(e-l)*l+e*(e-2*l)*w≤l*l*(l-w)→
      p*(e-p)+20*(p-w)<1+r*w-c*p+5*(l-w)*(p-w)):=by
  generalize hD:1+r*w-c*p=D
  have low:1+r*w≤D+c*p:=by omega
  have ll:=lo
  zify [wg,wl,pe,er,lo,show e≤4*l by omega,show l≤e by omega,
    show w≤e+l by omega] at lp lo hi left right budget low ⊢
  exact price68 lp (by omega) hi left right budget
    (Int.natCast_nonneg w) (by omega) (by omega) (by omega) (Int.natCast_nonneg D) low

theorem cuts69 (aa:a≤8) (size:Short69 (L a b) e) (lc:L a b<c)
    (lo:2*L a b≤e) (hi:e≤3*L a b) (er:e≤r)
    (left:2*e≤5*L a b ∨ e*L a b≤(r-e)*(4*L a b-e))
    (right:e*e≤r*(e-L a b)) (budget:c*e≤r*L a b) (wl:w<L a b):
    V24U2.cut a (L a b) e c r 5 w:=by
  have cp:0<c:=by omega
  unfold V24U2.cut
  split
  · apply boundWithInterval cp (le_max_left w _) (min_le_left e _)
    intro p wg pe low high
    exact (clip69 (by omega) lo hi er left right budget wg wl.le pe).1
      (inside69 lc (by omega) low high)
  rename_i h
  apply (exactTwo cp (show w≤e by omega)).mpr
  intro p wg pe
  have q:=(clip69 (by omega) lo hi er left right budget wg wl.le pe).2
    (allowance69 size lo hi (by omega))
  have four:4≤L a b-w:=by unfold Short69 at size;omega
  have id:5*(L a b-w)=5*(L a b-w-(5-1))+20:=by omega
  rw [id,Nat.add_mul] at q
  omega

theorem grid69 (st:Strict a b c) (ha:7≤a) (aa:a≤8) (hb:57≤b) (edge:L a b<c)
    (lo:2*L a b≤deficit a b c) (hi:deficit a b c+4<3*b)
    (extra:a=7→2*b+16≤deficit a b c)
    (size:Short69 (L a b) (deficit a b c))
    (left:2*deficit a b c≤5*L a b ∨ deficit a b c*L a b≤
      (expected a b c-deficit a b c)*(4*L a b-deficit a b c))
    (right:deficit a b c*deficit a b c≤expected a b c*(deficit a b c-L a b)):
    GridSpan a b c (expected a b c):=by
  have ab:=st.ordered₁
  have form:L a b+2=a+b:=by unfold L;omega
  obtain ⟨eq,pay,_⟩:=Reduction980.volume (c:=c) st.first ab (by omega)
  have cr:c≤expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    exact (Nat.mul_le_mul_left c (by omega : L a b≤deficit a b c)).trans pay
  have fit:Bank29.Feasible a b (deficit a b c) 4:=by
    by_cases seven:a=7
    · subst a
      exact SmallWThin.feasibleThree (by omega) (extra rfl) hi
    exact SmallWBand.fiveFeasible (by omega) hb (by omega) (by omega) (fun _=>hi)
  have wide:=Nat.mul_le_mul_right b ha
  let mark:=Fin.castLEEmb (by omega : 4+1≤expected a b c)
  have bank:=Bank29.real89 (by omega : 0<4) (by omega : 4+1<a) ab
    (by omega : expected a b c≤a*b) fit mark (Fin (expected a b c-c))
  apply gridCuts ab (by omega) (by omega) (by omega) cr pay _ mark bank
  refine ⟨by omega,by omega,by omega,edge,(by omega : L a b≤deficit a b c),
    (by omega : deficit a b c+(4+1+1)≤expected a b c),
    (by omega : deficit a b c≤(4+1)*(L a b-(4+1)+1)),?_⟩
  intro i
  exact cuts69 aa size edge lo (by omega) (by omega) left right pay i.isLt

#print axioms allowance69
#print axioms clip69
#print axioms grid69
end RectangularH3.U2Jan
