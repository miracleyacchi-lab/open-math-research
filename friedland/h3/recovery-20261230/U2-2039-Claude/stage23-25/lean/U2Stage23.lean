import U2Audit22

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.PaperPencil
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 75000

/-- The two strong inequalities for five marks in the upper strip a = 8
    require real enlargement. The estimate uses the cap only on the
    original support, never as a hypothesis on the expanded plane. -/
theorem separation23 {b t c w p D : ℤ} (hb : 90≤b) (ht : 0≤t) (tb : t≤b)
    (hc : 3*c≤5*b+31+3*t) (hw : 0≤w) (hp : 0≤p)
    (low : 1+(5*b+t)*w≤D+c*p)
    (gate : D+(p-w)*(b+6-w)≤w*(3*b-t-p))
    (five : D+5*(b+6-w)*(p-w)≤p*(3*b-t-p)) :
    4*b+72+5*t<6*w ∧ 5*b+73+6*t<3*p := by
  let Y:=2*b+13+3*t
  let U:=4*b+72+5*t-6*w
  let X:=5*w-2*p
  let K:=b+2*t-6+w
  let G:=(4*t-120-5*w)*Y+(4*b+236)*K
  have yp : 0<Y := by dsimp [Y];omega
  have cap:=mul_le_mul_of_nonneg_right hc hp
  have wg : 3*K*w≤Y*p := by
    unfold K Y
    nlinarith only [low,gate,cap]
  have sq : 3*(X*X+4+(4*t-120-5*w)*w)+(4*b+236)*p ≤ 0 := by
    unfold X
    nlinarith only [low,five,cap]
  have cost : 2*(X*X+4)*Y+2*G*w ≤ 0 := by
    unfold G
    nlinarith only [mul_le_mul_of_nonneg_right sq yp.le,
      mul_le_mul_of_nonneg_left wg (show 0≤4*b+236 by omega)]
  have gn : 2*G<0 := by
    by_contra! h
    nlinarith only [cost,mul_pos (show 0<X*X+4 by nlinarith only [sq_nonneg X]) yp,
      mul_nonneg h hw]
  have calcG : 2*G=2*b*t+28*b-t*t+253*t-1848+(2*b-57+5*t)*U := by
    dsimp [G,K,Y,U]
    ring
  have wk : 4*b+72+5*t<6*w := by
    by_contra! fails
    have pos : 0≤U := by unfold U;omega
    nlinarith only [gn,calcG,hb,ht,mul_le_mul_of_nonneg_right tb ht,
      mul_nonneg (show 0≤b by omega) ht,mul_nonneg (show 0≤2*b-57+5*t by omega) pos]
  refine ⟨wk,?_⟩
  by_contra! smallP
  have kk : 10*b+36+17*t≤6*K := by unfold K;omega
  have yb := mul_le_mul_of_nonneg_left smallP yp.le
  have uw := mul_le_mul wk.le kk (by omega) (by omega)
  dsimp [Y] at wg yb
  nlinarith only [yb,wg,uw,hb,ht,mul_nonneg (show 0≤b by omega) ht,sq_nonneg t]

theorem cap23 {b t c : ℤ} (hb : 90≤b) (ht : 0≤t) (small : 5*t≤b)
    (cost : c*(3*b-t)≤(5*b+t)*(b+6)) : 3*c≤5*b+31+3*t := by
  apply le_of_mul_le_mul_right _ (show 0<3*b-t by omega)
  nlinarith only [cost,small,ht,mul_nonneg (show 0≤b-36-3*t by omega) ht]

#print axioms separation23
#print axioms cap23

open MvPolynomial
variable {b c E r w p D : ℕ}

theorem separatedNat (hb : 90≤b) (lo : 14*b<5*E) (hi : E≤3*b)
    (vol : r+E=8*b) (cost : c*E≤r*(b+6)) (wp : w≤p) (pe : p≤E) (wl : w<b+6)
    (low : 1+r*w≤D+c*p) (gate : D+(p-w)*(b+6-w)≤w*(E-p))
    (five : D+5*(b+6-w)*(p-w)≤p*(E-p)) :
    4*b+72+5*(3*b-E)<6*w ∧ c+14+(3*b-E)<p ∧ 5*b+73+6*(3*b-E)<3*p := by
  zify [wp,pe,wl.le,hi] at hb lo vol cost low gate five ⊢
  let t : ℤ := 3*(b:ℤ)-(E:ℤ)
  have ht : 0≤t := by unfold t;exact sub_nonneg.mpr (by exact_mod_cast hi)
  have small : 5*t≤b := by unfold t;omega
  have he : (E:ℤ)=3*b-t := by unfold t;omega
  have hr : (r:ℤ)=5*b+t := by unfold t;omega
  rw [hr,he] at cost
  rw [hr] at low
  rw [he] at gate five
  have bound:=cap23 hb ht small cost
  have :=separation23 hb ht (by omega) bound (Int.natCast_nonneg w) (Int.natCast_nonneg p) low gate five
  unfold t at *
  omega

local instance (a b r : ℕ) : Fintype (SharedSpine.MarkPairArm a b r) := by
  unfold SharedSpine.MarkPairArm
  infer_instance

theorem noShort23 {D g l w p e : ℕ} (large : 4≤l-w)
    (cut : p*(e-p)<D+5*(l-w-(5-1))*g)
    (raw : D+5*(l-w)*g≤p*(e-p)+5*4*g) : False := by
  have sub := Nat.mul_le_mul_right g (Nat.mul_le_mul_left 5 large)
  rw [Nat.mul_sub 5 (l-w) (5-1),Nat.sub_mul] at cut
  omega

/-- Same generic peak and the attained subset ranks used in the 49/50
    comparison. This records the actual expanded dimension (the empty
    subset), not an arbitrary p that satisfies the numerical constraints. -/
def expanded23 (b c r μ p₀ w p : ℕ) : Prop :=
  let O:=Fin (r-c)
  (∀ u:PaperRawPairVars1716 8 b r O→ℂ, ((paperRawKernelPoly1716 8 b r O).map (eval u)).rank ≤ μ) ∧
    HighTruePWPeak2227 (a:=8) (b:=b) (r:=r) O μ p₀ w ∧
    ∃ mx:Fin (r+1)→ℕ, p=8*b-r+r*w+r-mx 0 ∧
      (∀ u F,paperRawPairLayer1716 (a:=8) (b:=b) (r:=r) (O:=O) μ u F →
        ∀ (t:Fin (r+1)) (s:Fin t.val↪Fin r),
          ((paperRawSubsetPolyP60 8 b r t.val O s).map (eval (Sum.elim u F))).rank≤mx t) ∧
      (∃ u F,paperRawPairLayer1716 (a:=8) (b:=b) (r:=r) (O:=O) μ u F ∧
        ∀ (t:Fin (r+1)) (s:Fin t.val↪Fin r),
          ((paperRawSubsetPolyP60 8 b r t.val O s).map (eval (Sum.elim u F))).rank=mx t)

def separatedPeak (b c : ℕ) : Prop :=
  let E:=deficit 8 b c
  let r:=expected 8 b c
  let t:=3*b-E
  ∃ μ p₀ w p, expanded23 b c r μ p₀ w p ∧ p₀≤c ∧ c+14+t<p ∧ 5*b+73+6*t<3*p ∧
    4*b+72+5*t<6*w ∧ w<L 8 b ∧ w≤p ∧ p≤E ∧
    (1+r*w-c*p)+(p-w)*(L 8 b-w)≤w*(E-p) ∧ (1+r*w-c*p)+5*(L 8 b-w)*(p-w)≤p*(E-p)

theorem separationActual (st : Strict 8 b c) (hb : 90≤b)
    (lo : 14*b<5*deficit 8 b c) (hi : deficit 8 b c≤3*b)
    (bad : ¬GridSpan 8 b c (expected 8 b c)) : separatedPeak b c := by
  classical
  have ab:=st.ordered₁
  have form:L 8 b=b+6:=by unfold L;omega
  obtain ⟨vol,pay,_⟩:=Reduction980.volume (c:=c) st.first ab (by omega)
  have cr:c≤expected 8 b c:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L 8 b by omega)
    exact (Nat.mul_le_mul_left c (show L 8 b≤deficit 8 b c by omega)).trans pay
  let mark:=Fin.castLEEmb (by omega : 4+1≤expected 8 b c)
  have fit:=EightZ.fiveMarksZ (by omega) lo hi (.inr (by omega))
  have rb:expected 8 b c≤8*b:=by omega
  have hr:0<expected 8 b c:=by omega
  have bank:=Bank29.real89 (by omega : 0<4) (by omega : 4+1<8) ab rb fit mark (Fin (expected 8 b c-c))
  have E0:0<8*b-expected 8 b c:=by omega
  have ka:4+1≤8:=by decide
  have kb:4+1≤b:=by omega
  have base:8+b-2≤8*b-expected 8 b c:=by omega
  have mass:8*b-expected 8 b c≤(4+1)*(8+b-2-(4+1)+1):=by omega
  have room:8*b-expected 8 b c+(4+1+1)≤expected 8 b c:=by omega
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,weak⟩ :=
    paper_true_any_k_physical_record_gives_small_w_B2_at_original_peak (k:=4) hr rb cr E0 ka kb bad mark bank
  have pe' : p≤deficit 8 b c :=pe
  have late : 4+(8-1)≤w := by
    by_contra! small
    have cut:=EightZ.shortZ (by omega) form vol pay lo hi (Or.inl rfl) (by omega) wp pe'
    have raw:=weak (by omega)
    change 1+expected 8 b c*w-c*p+5*(L 8 b-w)*(p-w)≤p*(deficit 8 b c-p)+5*4*(p-w) at raw
    exact noShort23 (by omega) cut raw
  obtain ⟨wl,s49,s50⟩:=paper_any_k_same_expanded_original_profile_gives_both_strong_bounds
    (τ:=4+1) (h:=4) hr rb cr (by omega) (by omega) (by omega) ka kb le_rfl
    (by omega) ka kb base mass (by omega) room bad mx pc wp pe fix cap peak ub att
    (by omega) pay E0 late mark bank
  let D:=1+expected 8 b c*w-c*p
  have A:D+(p-w)*(L 8 b-w)≤w*(deficit 8 b c-p):=s49
  have B:D+5*(L 8 b-w)*(p-w)≤p*(deficit 8 b c-p):=s50
  have final:=And.intro A B
  rw [form] at A B pay
  have sep:=separatedNat hb lo hi vol pay wp pe' (by omega) (by unfold D;omega) A B
  exact ⟨mu,p0,w,p,⟨cap,peak,mx,fix,ub,att⟩,pc,sep.2.1,sep.2.2,sep.1,wl,wp,pe',final⟩

theorem separationOnU2 (st : Strict 8 b c) (hp : P 8 b c) (hi : deficit 8 b c≤3*b)
    (hb : 90≤b) (bad : ¬ GridSpan 8 b c (expected 8 b c)) : separatedPeak b c := by
  have high:=(eight st hp hi hb).1
  exact separationActual st hb (by omega) hi bad

#print axioms separatedNat
#print axioms separationActual
#print axioms separationOnU2
end RectangularH3.U2Jan
