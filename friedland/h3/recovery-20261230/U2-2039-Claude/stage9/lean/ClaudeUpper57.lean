import SmallWExtra
import SmallV89
namespace RectangularH3.ClaudeUpper
open RectangularH3.SmallV89
open Backwards107 Backwards107.YearEnd Reduction980 V24U2
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

variable {l e d x y q k : ℕ} in
private theorem bounds (ha : 8 ≤ a) (hd : 2 ≤ d) (dd : d ≤ 6) (qd : q ≤ d) (dq : d ≤ q+1) :
    1 + (4+1-q)*(d-1) ≤ a ∧
    1 ≤ Bank29.P a 4 d q ∧ a-7 ≤ Bank29.U a 4 d q ∧ a-7 ≤ Bank29.H a 4 d q := by
  have z : 1 + (4+1-q)*(d-1) ≤ 7 := by
    interval_cases d <;> omega
  unfold Bank29.H Bank29.P Bank29.U Bank29.V
  omega

theorem fiveFeasible57 (ha : 8 ≤ a) (hb : 57 ≤ b) (he : b ≤ e) (be : e+4 < 4*b) (side : a=8→e+4<3*b) :
    Bank29.Feasible a b e 4 := by
  let d := (e+4)/b+1
  let x := (e+4)%b
  let y := b-(x+1)
  have hd : 2 ≤ d := Nat.succ_le_succ ((Nat.le_div_iff_mul_le (by omega : 0<b)).mpr (by omega))
  have dd : d ≤ 4 := Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr (by omega))
  have xy : x+y+1=b := by
    have m : x<b := Nat.mod_lt _ (by omega)
    unfold y
    omega
  obtain ⟨h₁,p₁,u₁,v₁⟩:=bounds ha hd (by omega) le_rfl (by omega)
  obtain ⟨h₂,p₂,u₂,v₂⟩:=bounds (q:=d-1) ha hd (by omega) (by omega) (by omega)
  have add {f:ℕ → ℕ} {n:ℕ} (g:n ≤ f d) (j:n ≤ f (d-1)) :
      (b-1)*n ≤ Bank29.after d x y f := by
    rw [show b-1=x+y by omega,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ g) (Nat.mul_le_mul_left _ j)
  have cap : 4*4+4*d*(a-(4+1)) ≤ (b-1)*(a-7) := by
    have h:=Nat.mul_le_mul_left (a-7) (show 56≤b-1 by omega)
    have u:=Nat.mul_le_mul_right (a-(4+1)) (show 4*d≤16 by omega)
    rw [Nat.mul_comm (a-7) (b-1)] at h
    by_cases w:a=8
    · have lt:d≤3:=Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr (side w))
      rw [w] at *;omega
    omega
  exact ⟨hd,by omega,h₁,fun _=>h₂,le_trans (by omega : 4*4≤(b-1)*1) (add p₁ p₂),
    le_trans (by omega : 4*d*(a-(4+1))≤(b-1)*(a-7)) (add u₁ u₂),cap.trans (add v₁ v₂)⟩



theorem boundWithInterval {E c r w B lo hi : ℕ} (cp : 0<c) (low : w≤lo) (high : hi≤E)
    (h : ∀ p : ℕ, w≤p → p≤E → lo≤p → p≤hi → p*(E-p)<1+r*w-c*p+B*(p-w)) :
    bounded E c r w B lo hi := by
  let q:=r*w/c
  let v:=vertex (E+c) B lo (min q hi)
  let z:=vertex E B (max lo (q+1)) hi
  have lin (p : ℕ) (l : w≤p) (u : p≤E) (l₀:lo≤p) (u₀:p≤hi) : E*p+B*w<1+r*w-c*p+p*p+B*p := by
    have a:=Nat.mul_le_mul_left p u
    have b:=Nat.mul_le_mul_left B l
    have t:=h _ l u l₀ u₀
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm p E] at t
    rw [Nat.mul_comm p E] at a
    omega
  constructor
  · intro ok
    change lo≤min q hi at ok
    have vv : lo≤v ∧ v≤min q hi := ⟨le_max_left _ _,max_le ok (min_le_left _ _)⟩
    have vc : c*v≤r*w := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le cp).mp (le_trans vv.2 (min_le_left _ _))
    have vv':=le_trans vv.2 (min_le_right q hi)
    have t:=lin v (low.trans vv.1) (vv'.trans high) vv.1 vv'
    change (E+c)*v+B*w<1+r*w+v*v+B*v
    rw [Nat.add_mul]
    omega
  intro ok
  change max lo (q+1)≤hi at ok
  have zz : max lo (q+1)≤z ∧ z≤hi := ⟨le_max_left _ _,max_le ok (min_le_left _ _)⟩
  have zc : r*w<c*z := by
    rw [Nat.mul_comm c z,←Nat.div_lt_iff_lt_mul cp]
    exact le_trans (le_max_right _ _) zz.1
  have t:=lin z ((low.trans (le_max_left lo (q+1))).trans zz.1) (zz.2.trans high) ((le_max_left _ _).trans zz.1) zz.2
  change E*z+B*w<z*z+B*z
  omega

variable {a b c r e l w p d:ℕ}

private theorem inside716 (lc:l<c) (lp:0<l)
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

private theorem clipNat (lp:0<l) (lo:2*l≤e) (hi:e≤3*l) (rb:2*e≤r)
    (budget:c*e≤r*l) (wg:w≤p) (wl:w≤l) (pe:p≤e):
    (1+r*w-c*p+p*l≤w*(e+l-w)→p*(e-p)<1+r*w-c*p+5*(l-w)*(p-w)) ∧
    (3*w≤l→2*(p*(e-p))<2*(1+r*w-c*p)+9*(l-w)*(p-w)):=by
  generalize hD:1+r*w-c*p=D
  have low:1+r*w≤D+c*p:=by omega
  zify [wg,wl,pe,show w≤e+l by omega] at lp lo hi rb budget low ⊢
  exact clip716 lp lo hi rb budget (Int.natCast_nonneg w) (by omega) (by omega)
    (by omega) (Int.natCast_nonneg D) low

theorem upperCut (ha:8≤a) (aa:a≤11) (hb:57≤b) (lc:L a b<c)
    (lo:2*L a b≤e) (hi:e≤3*L a b) (rb:2*e≤r)
    (budget:c*e≤r*L a b) (wl:w<L a b):V24U2.cut a (L a b) e c r 5 w:=by
  have form:L a b+2=a+b:=by unfold L;omega
  have cp:0<c:=by omega
  unfold V24U2.cut
  split
  · apply boundWithInterval cp (le_max_left w _) (min_le_left e _)
    intro p wg pe left right
    exact (clipNat (by omega) lo hi rb budget wg wl.le pe).1
      (inside716 lc (by omega) left right)
  rename_i h
  apply (exactTwo cp (show w≤e by omega)).mpr
  intro p wg pe
  have q:=(clipNat (by omega) lo hi rb budget wg wl.le pe).2 (by omega)
  have top:9*(L a b-w)≤2*(5*(L a b-w-(5-1))):=by omega
  nlinarith only [q,Nat.mul_le_mul_right (p-w) top]

/-- V24 §§7.37–40 and (89). The bounded interval gives the stronger
one-mark constraint at the same five marked points. -/
theorem upper (st:Strict a b c) (ha:8≤a) (aa:a≤11) (hb:57≤b) (lc:L a b<c)
    (lo:2*L a b≤deficit a b c) (hi:deficit a b c≤3*b) (third:3*deficit a b c≤a*b)
    (side:a=8→deficit a b c+4<3*b):
    GridSpan a b c (expected a b c):=by
  have ab:=st.ordered₁
  have form:L a b+2=a+b:=by unfold L;omega
  obtain ⟨eq,pay,_⟩:=volume (c:=c) st.first ab (by omega)
  have cr:c≤expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    exact (Nat.mul_le_mul_left c (by omega : L a b≤deficit a b c)).trans pay
  have fit:=fiveFeasible57 ha hb (show b≤deficit a b c by omega) (by omega) side
  let mark:=Fin.castLEEmb (by omega : 4+1≤expected a b c)
  have bank:=Bank29.real89 (by omega : 0<4) (by omega : 4+1<a) ab
    (by omega : expected a b c≤a*b) fit mark (Fin (expected a b c-c))
  apply gridCuts ab (by omega) (by omega) (by omega) cr pay _ mark bank
  refine ⟨by omega,by omega,by omega,lc, (by omega : L a b≤deficit a b c),
    (by omega : deficit a b c+(4+1+1)≤expected a b c),
    (by omega : deficit a b c≤(4+1)*(L a b-(4+1)+1)),?_⟩
  intro i
  exact upperCut ha aa hb lc lo (by omega) (by omega) pay i.isLt

#print axioms upper
end RectangularH3.ClaudeUpper
