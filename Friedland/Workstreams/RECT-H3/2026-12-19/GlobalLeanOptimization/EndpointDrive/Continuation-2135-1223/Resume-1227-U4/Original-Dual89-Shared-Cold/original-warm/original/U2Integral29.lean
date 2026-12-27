import U2Convex29
import U2CanonicalThirdThresholdForTheSameMaximalProfileOnTheWholeTrueSecondLeafDec25
import U2CriticalRankFractionalSlackIsTheOnlyWidthObstruction1225
open RectangularH3 RectangularH3.Gale RectangularH3.SharedSpine RectangularH3.PaperPencil RectangularH3.Backwards107
namespace RectangularH3.V24U2

set_option maxHeartbeats 3000000

/-- Retain both coefficients given by the V24 physical record before taking
the uniform real lower bound. -/
def slope (a b k w :ℕ) :=
 if (k-1)+(a-1) ≤ w then k*(L a b -w) else k*(L a b -w-(k-1))

def checks (a b c r k : ℕ) : Prop :=
 ∀ i : Fin (L a b), twoTests (a*b-r) c r i.val (slope a b k i.val)

instance (a b c r k : ℕ) : Decidable (checks a b c r k) := by unfold checks; infer_instance

def Obstacle (a b c r k : ℕ) :=
  ∃ mu p0 w : ℕ,
    (∀ u : PaperRawPairVars1716 a b r (Fin (r-c)) → ℂ,
      ((paperRawKernelPoly1716 a b r (Fin (r-c))).map ⇑(MvPolynomial.eval u)).rank ≤ mu) ∧
    HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w ∧ w<L a b ∧
    ¬ twoTests (a*b-r) c r w (slope a b k w)

theorem obstruction {a b c r h:ℕ} (ar:a≤r)(br:b≤r)(rb:r≤a*b)(cr:c≤r)(cp:0<c)
    (cheap:2*h≤b) (hc:2≤h) (ka:h+1≤a) (kb:h+1≤b) (el:a+b-2≤a*b-r)
    (low:a*b-r≤3*b)(a4:4≤a) (room:a*b-r+4≤r)
    (budget:c*(a*b-r)≤r*(a+b-2))
    (bad : ¬GridSpan a b c r)
    (mark:Fin (h+1)↪Fin r)
    (bank:Paper721ActualWholeAliasedBank1753 a b r (Fin (r-c)) (Fin (h+1))
      (Fin (a-(h+1))) (Fin (b-(h+1))) mark):Obstacle a b c r (h+1):=by
  classical
  let l:=a+b-2; let E:=a*b-r
  have kr:h+1≤r:=ka.trans ar
  have hr:0<r:=by omega
  have e0:0<E:=by dsimp only [E];omega
  have er:E≤r:=by dsimp only [E];omega
  have mass:E≤3*(a+b-2-3+1):=by dsimp only [E];omega
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,weak⟩:=
    paper_true_any_k_physical_record_gives_small_w_B2_at_original_peak (k:=h) hr rb cr e0 ka kb bad mark bank
  let D:=1+r*w-c*p
  have both : w<l ∧ D+slope a b (h+1) w*(p-w) ≤ p*(E-p) := by
    by_cases mix:h+(a-1)≤w
    · obtain ⟨wl,_,strong⟩:=paper_any_k_same_expanded_original_profile_gives_both_strong_bounds (τ:=3) (h:=h)
        hr rb cr ar br (by decide) (by omega) (by omega) (by omega) kr ka kb el mass
        (by omega) room bad mx pc wp pe fix cap peak ub att er budget e0 mix mark bank
      change w<l at wl
      change D+(h+1)*(l-w)*(p-w)≤p*(E-p) at strong
      refine ⟨wl,?_⟩
      simpa only [slope,Nat.add_sub_cancel,if_pos mix,L,l] using strong
    · have wl:w<l:=by unfold l;omega
      have ww:=weak wl.le
      change D+(h+1)*(l-w)*(p-w)≤p*(E-p)+(h+1)*h*(p-w) at ww
      have hm:h≤l-w := by unfold l;omega
      have sub:=Nat.mul_le_mul_right (p-w) (Nat.mul_le_mul_left (h+1) hm)
      refine ⟨wl,?_⟩
      unfold slope
      rw [Nat.add_sub_cancel,if_neg mix]
      change D+(h+1)*(l-w-h)*(p-w)≤p*(E-p)
      rw [Nat.mul_sub (h+1) (l-w) h,Nat.sub_mul]
      omega
  refine ⟨mu,p0,w,cap,peak,both.1,?_⟩
  intro ok
  exact (Nat.not_lt.mpr both.2) ((exactTwo cp (wp.trans pe)).mp ok p wp pe)


/-- The allocation hypotheses of the native integer rectangle, retaining
only the physical part. The bound on K is not needed. -/
def Rectangle (a b c k : ℕ) := ∃ n m o j B u T : ℕ,
 k=n+2+m ∧ o=n+2+m*(n+1) ∧ deficit a b c=(n+1)*B+u ∧
 u≤B ∧ o+j=a ∧ B+k=b ∧ k≤a ∧ k≤T ∧ (a-1)*k≤j*T ∧ T*(n+2)≤B ∧ 3≤k

def Range (a b c:ℕ) := L a b≤deficit a b c ∧
  deficit a b c≤3*b ∧ deficit a b c+4 ≤ expected a b c

theorem chartObstacle {a b c k:ℕ} (st:Strict a b c) (rs:Range a b c)
    (box:Rectangle a b c k) (bad:¬GridSpan a b c (expected a b c)):
    Obstacle a b c (expected a b c) k := by
  rcases rs with ⟨el,low,room⟩
  obtain ⟨n,m,o,j,B,u,T,kdef,odef,height,uB,aa,bb,ka,kt,paid,size,minK⟩:=box
  have ac:=st.first
  have ab:=st.ordered₁
  have bc:=st.ordered₂
  have ⟨total,budget⟩:=m2_true_ceil_pays_712_1011 st
  have cr: c≤expected a b c := by
    exact Nat.le_of_mul_le_mul_left
      (budget.trans ((Nat.mul_le_mul_left _ el).trans (Nat.mul_comm ..).le))
      (show 0<deficit a b c by unfold L at el;omega)
  have rb:expected a b c≤a*b:=by omega
  let mark:Fin k↪Fin (expected a b c):=Fin.castLEEmb (by omega)
  have eq:a*b-expected a b c=(n+1)*B+u:=height
  have physical:=u2_arbitrary_original_native_pivot_rectangle_pays_the_all_q_physical_bank
    (n:=n) (m:=m) (h:=n+2) (k:=k) (o:=o) (T:=T) (B:=B) (j:=j) (u:=u)
    rfl kdef odef eq uB aa bb rb kt (by rwa [aa]) size (O:=Fin (expected a b c-c)) mark
  have cut:b-k=B:=by omega
  have cheap:T*2≤B:=(Nat.mul_le_mul_left T (show 2≤n+2 by omega)).trans size
  rw [Nat.mul_comm] at budget
  cases k with
  | zero => omega
  | succ h =>
    apply obstruction (h:=h) (by omega) (by omega) rb cr (by omega) (by omega) (by omega)
      ka (by omega) el low ac room budget bad mark
    rw [cut]
    exact physical

/-- The width is chosen after the physical maximum w. Different legal
rectangles may therefore be used at different w. -/
def Integral (a b c:ℕ) := Range a b c ∧ ∀ i:Fin (L a b), ∃ k,
  Rectangle a b c k ∧ twoTests (deficit a b c) c (expected a b c) i.val (slope a b k i.val)

theorem integralValid : Valid Integral := by
  rintro a b c st ⟨rs,f⟩
  have ac:=st.first
  have lp:0<L a b:=by unfold L;omega
  have r0:0<expected a b c:=by have :=rs.2.2;omega
  by_contra bad
  obtain ⟨k,init,_⟩:=f ⟨0,lp⟩
  obtain ⟨mu,p,w,cap,peak,wl,_⟩:=chartObstacle st rs init bad
  obtain ⟨t,recipe,ok⟩:=f ⟨w,wl⟩
  obtain ⟨mu',p',w',cap',peak',_,fails⟩:=chartObstacle st rs recipe bad
  have eq:=(high_peaks_agree_across_genuine_layers2227 r0 peak peak' cap cap').2.2
  subst w'
  exact fails ok

theorem fixed {a b c k:ℕ} (rs:Range a b c)
    (box:Rectangle a b c k) (ok:checks a b c (expected a b c) k):Integral a b c :=
  ⟨rs,fun i=>⟨k,box,ok i⟩⟩

#print axioms obstruction
#print axioms integralValid
end RectangularH3.V24U2
