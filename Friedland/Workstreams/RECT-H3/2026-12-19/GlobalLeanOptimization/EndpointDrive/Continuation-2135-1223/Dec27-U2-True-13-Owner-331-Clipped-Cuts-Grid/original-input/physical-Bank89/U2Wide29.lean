import U2Clipped29
open RectangularH3 RectangularH3.Gale RectangularH3.SharedSpine RectangularH3.PaperPencil RectangularH3.Backwards107
namespace RectangularH3.V24U2
set_option maxHeartbeats 3000000

def Test (a b c r k:ℕ) :=
  let l:=L a b
  let E:=a*b-r
  3≤k ∧ k≤a ∧ 2*(k-1)≤b ∧ l<c ∧ l≤E ∧ E+(k+1)≤r ∧ E≤k*(l-k+1) ∧
  ∀ i:Fin l, cut a l E c r k i.val

instance (a b c r k:ℕ) : Decidable (Test a b c r k) := by
  unfold Test
  dsimp only
  infer_instance

/-- The support threshold τ=k applies without the U2 hypothesis E≤3b.
Both natural lower bounds are used for large w. -/
theorem gridCuts {a b c r k:ℕ} (ab:a≤b) (ar:a≤r)(br:b≤r)(rb:r≤a*b)(cr:c≤r)
    (budget:c*(a*b-r)≤r*L a b)
    (pay:Test a b c r k)
    (mark:Fin k↪Fin r)
    (bank:Paper721ActualWholeAliasedBank1753 a b r (Fin (r-c)) (Fin k)
      (Fin (a-k)) (Fin (b-k)) mark):GridSpan a b c r:=by
  classical
  by_contra bad
  obtain ⟨minK,ka,cheap,lc,le,room,mass,good⟩:=pay
  cases k with
  | zero => omega
  | succ h =>
    let l:=L a b;let E:=a*b-r
    have ll:l=a+b-2:=rfl
    have lp:0<l:=by omega
    have kb:h+1≤b:=ka.trans ab
    have kr:h+1≤r:=ka.trans ar
    have hr:0<r:=by omega
    have e0:0<E:=by dsimp only [E];omega
    have er:E≤r:=by dsimp only [E];omega
    obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,weak⟩:=
      paper_true_any_k_physical_record_gives_small_w_B2_at_original_peak (k:=h) hr rb cr e0 ka kb bad mark bank
    let D:=1+r*w-c*p
    by_cases mix:h+(a-1)≤w
    · obtain ⟨wl,s49,s50⟩:=paper_any_k_same_expanded_original_profile_gives_both_strong_bounds (τ:=h+1) (h:=h)
        hr rb cr ar br (by omega) ka kb le_rfl kr ka kb le mass
        (by omega) room bad mx pc wp pe fix cap peak ub att er budget e0 mix mark bank
      change w<l at wl
      have check:=good ⟨w,wl⟩
      change cut a l E c r (h+1) w at check
      unfold cut at check
      rw [Nat.add_sub_cancel,if_pos mix] at check
      rw [Nat.mul_comm (p-w)] at s49
      have limits:=clip lp lc wl.le wp pe s49
      exact (Nat.not_lt.mpr s50) (bounded_sound (by omega) wp pe check limits.1 limits.2)
    have wl:w<l:=by omega
    have check:=good ⟨w,wl⟩
    change cut a l E c r (h+1) w at check
    unfold cut at check
    rw [Nat.add_sub_cancel,if_neg mix] at check
    have ww:=weak wl.le
    change D+(h+1)*(l-w)*(p-w)≤p*(E-p)+(h+1)*h*(p-w) at ww
    have hm:h≤l-w := by omega
    have sub:=Nat.mul_le_mul_right (p-w) (Nat.mul_le_mul_left (h+1) hm)
    have contrary:= (exactTwo (by omega) (wp.trans pe)).mp check p wp pe
    change p*(E-p)<D+(h+1)*(l-w-h)*(p-w) at contrary
    rw [Nat.mul_sub (h+1) (l-w) h,Nat.sub_mul] at contrary
    omega

def Wide (a b c:ℕ) := ∃ k, Rectangle a b c k ∧ Test a b c (expected a b c) k

theorem wideValid : Valid Wide := by
  rintro a b c st ⟨k,box,pay⟩
  obtain ⟨n,m,o,j,B,u,T,kdef,odef,height,uB,aa,bb,ka,kt,paid,size,minK⟩:=box
  have ac:=st.first
  have ab:=st.ordered₁
  have bc:=st.ordered₂
  have ⟨total,budget⟩:=m2_true_ceil_pays_712_1011 st
  have el:L a b≤deficit a b c:=pay.2.2.2.2.1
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
  have dis:b-k=B:=by omega
  rw [Nat.mul_comm] at budget
  apply gridCuts ab (by omega) (by omega) rb cr budget pay mark
  rw [dis]
  exact physical

theorem cap843 : GridSpan 13 98 213 843 := by
  change GridSpan 13 98 213 (expected 13 98 213)
  apply wideValid (by constructor <;> decide)
  refine ⟨6,⟨3,1,9,4,92,63,18,?_⟩,?_⟩ <;> decide +kernel

#print axioms gridCuts
#print axioms wideValid
#print axioms cap843
end RectangularH3.V24U2
