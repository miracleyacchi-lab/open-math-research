import U3AnyTrueOriginalFiveOrOtherOwnerNativeBankPaysTheEntireThirdAtThoseFormatsForEveryScopeDec27
namespace RectangularH3.V24U2
open RectangularH3
/-- Byte-identical original scalar coefficient from U2Integral29; omitted by the first selected stock because the single-bank proof used cut directly. -/
def slope (a b k w :ℕ) :=
 if (k-1)+(a-1) ≤ w then k*(L a b -w) else k*(L a b -w-(k-1))
end RectangularH3.V24U2
open RectangularH3 RectangularH3.PaperPencil RectangularH3.Backwards107
open RectangularH3.V24U2
namespace RectangularH3.Bank29
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

/-- At the threshold w=h+a−1 the smaller set of marks already permits
(49) and the larger set still gives the weak form of (50). -/
def dualTest (a b c r h:ℕ) : Prop :=
  let l:=L a b
  let E:=a*b-r
  7≤a ∧ 2≤h ∧ h+2<a ∧ 2*(h+1)≤b ∧ l<c ∧ l≤E ∧ E+(h+2)≤r ∧
  E≤(h+1)*(l-(h+1)+1) ∧ Feasible a b E h ∧ Feasible a b E (h+1) ∧
  ∀ i:Fin l, let w:=i.val
             if h+(a-1)≤w then
               let P:=w*(E+l-w)
               bounded E c r w (slope a b (h+2) w)
                 (max w ((1+r*w-P+(c-l-1))/(c-l))) (min E (P/l))
             else twoTests E c r w (slope a b (h+2) w)

theorem dualGrid {a b c h:ℕ} (st:Strict a b c)
    (ok:dualTest a b c (expected a b c) h) : GridSpan a b c (expected a b c) := by
  classical
  by_contra bad
  let r:=expected a b c
  let E:=a*b-r
  let l:=L a b
  obtain ⟨ha,h2,ka,cheap,lc,le,room,mass,small,large,tests⟩:=ok
  have ab:=st.ordered₁
  have bc:=st.ordered₂
  have ll:l=a+b-2:=rfl
  have lp:0<l:=by omega
  obtain ⟨cr,rr,_⟩:=paper_third_rank_range_p60 ha ab lc.le st.upper.le
  have br:=bc.le.trans cr
  have ar:=ab.trans br
  have budget:=(paper_expected_two_rank_bounds_p60 (a:=a) (b:=b) (c:=c) (by omega) (by omega) lc.le rr).1
  let M:=Fin.castLEEmb (ka.le.trans ar)
  let m:=Fin.castLEEmb (show h+1≤r by omega)
  have big:=real89 (by omega) ka ab rr large M (Fin (r-c))
  have tiny:=real89 (by omega) (by omega : h+1<a) ab rr small m (Fin (r-c))
  have hr:0<r:=by omega
  have ep:0<E:=by omega
  have er:E≤r:=by omega
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,weak⟩:=
    paper_true_any_k_physical_record_gives_small_w_B2_at_original_peak (k:=h+1)
      hr rr cr ep ka.le (by omega) bad M big
  let D:=1+r*w-c*p
  have weakPay (neg:¬h+1+(a-1)≤w) : w<l ∧ D+slope a b (h+2) w*(p-w)≤p*(E-p) := by
    have wl:w<l:=by omega
    have ww:=weak wl.le
    change D+(h+2)*(l-w)*(p-w)≤p*(E-p)+(h+2)*(h+1)*(p-w) at ww
    have hm:h+1≤l-w:=by omega
    have sub:=Nat.mul_le_mul_right (p-w) (Nat.mul_le_mul_left (h+2) hm)
    refine ⟨wl,?_⟩
    unfold V24U2.slope
    rw [show h+2-1=h+1 by omega,if_neg neg]
    change D+(h+2)*(l-w-(h+1))*(p-w)≤p*(E-p)
    rw [Nat.mul_sub (h+2) (l-w) (h+1),Nat.sub_mul]
    omega
  by_cases mix:h+(a-1)≤w
  · obtain ⟨wl,s49,_⟩:=paper_any_k_same_expanded_original_profile_gives_both_strong_bounds (τ:=h+1) (h:=h)
      hr rr cr ar br (by omega) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
      le mass (by omega) room bad mx pc wp pe fix cap peak ub att er budget ep mix m tiny
    have strong:D+slope a b (h+2) w*(p-w)≤p*(E-p) := by
      by_cases hi:h+1+(a-1)≤w
      · obtain ⟨_,_,s50⟩:=paper_any_k_same_expanded_original_profile_gives_both_strong_bounds (τ:=h+1) (h:=h+1)
          hr rr cr ar br (by omega) (by omega) (by omega) (by omega) (by omega) ka.le (by omega)
          le mass (by omega) room bad mx pc wp pe fix cap peak ub att er budget ep hi M big
        unfold V24U2.slope
        rw [show h+2-1=h+1 by omega,if_pos hi]
        exact s50
      exact (weakPay hi).2
    have check:=tests ⟨w,wl⟩
    dsimp only at check
    rw [if_pos mix] at check
    rw [Nat.mul_comm (p-w)] at s49
    have limits:=clip lp lc wl.le wp pe s49
    exact (Nat.not_lt.mpr strong) (bounded_sound (by omega) wp pe check limits.1 limits.2)
  obtain ⟨wl,pay⟩:=weakPay (by omega)
  have check:=tests ⟨w,wl⟩
  dsimp only at check
  rw [if_neg mix] at check
  exact (Nat.not_lt.mpr pay) ((exactTwo (by omega) (wp.trans pe)).mp check p wp pe)

/-- The full genuine two-mark-count bank, not enumerated examples. -/
def actualDualBankScopeDec27 : Scope := fun a b c => ∃ h, dualTest a b c (expected a b c) h
theorem actualDualBankScopeValidDec27 : Valid actualDualBankScopeDec27 := by
  rintro a b c st ⟨h,t⟩
  exact dualGrid st t
#check @dualGrid
#print axioms dualGrid
#check @actualDualBankScopeValidDec27
#print axioms actualDualBankScopeValidDec27
end RectangularH3.Bank29
namespace RectangularH3.Backwards107.YearEnd
/-- Every exact fourth-input original guard remains after excluding only the
independently constructed original two-mark-count bank. -/
theorem fourth_at_every_actual_scope_is_exactly_nonpay_for_the_genuine_dual_bank_dec27 (P:Scope):
 RootPortFourth198 P ↔ RootPortFourth198 (fun a b c=>P a b c ∧ ¬Bank29.actualDualBankScopeDec27 a b c) := by
 constructor
 · intro h a b c s g
   exact h s ⟨g.1.1,g.2⟩
 · intro h a b c s g lo hi ha no hard
   classical
   by_cases paid:Bank29.actualDualBankScopeDec27 a b c
   · exact Bank29.actualDualBankScopeValidDec27 s paid
   · exact h s ⟨⟨g.1,paid⟩,g.2⟩ lo hi ha no hard
#check @fourth_at_every_actual_scope_is_exactly_nonpay_for_the_genuine_dual_bank_dec27
#print axioms fourth_at_every_actual_scope_is_exactly_nonpay_for_the_genuine_dual_bank_dec27
end RectangularH3.Backwards107.YearEnd
