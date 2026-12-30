import SelectedFiniteCoreNamespaces2039

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.Reduction980
open ThirdV

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Corr715 cannot cover an E>3b window once a≤b.  This is the
exact arithmetic branch used in ready1241. -/
theorem fa_not_ready2039 {a b c : ℕ} (ha : 13≤a) (ab : a≤b)
    (high : 3*b<deficit a b c) : ¬ ready1241 a b c := by
  intro ready
  unfold ready1241 at ready
  dsimp only at ready
  obtain ⟨_,corr⟩:=ready
  unfold Corr715 at corr
  dsimp only at corr
  obtain ⟨_,_,_,room⟩:=corr
  have h : deficit a b c - L a b + (a-2) ≤ b := by omega
  unfold L at h
  omega

/-- The Z and active1267 terms are disjoint from the original FA a-window. -/
theorem fa_not_done2039 {a b c:ℕ} (ha:13≤a) (ab:a≤b)
    (high:3*b<deficit a b c) : ¬ done1275 a b c := by
  intro good
  unfold done1275 at good
  rcases good with four|ready|z|active
  · omega
  · exact fa_not_ready2039 ha ab high ready
  · unfold usableStrongZ at z
    rcases z with basic|strong
    · unfold usableZ at basic
      rcases basic with small|small|small|small|middle
      · exact (by omega : a≠5) small.1
      · exact (by omega : a≠6) small.1
      · exact (by omega : a≠7) small.1
      · exact (by omega : a≠8) small.1
      · unfold middleZ at middle
        dsimp only at middle
        omega
    · unfold strong5Z at strong
      dsimp only at strong
      omega
  · unfold active1267 active1263 at active
    dsimp only at active
    rcases active.2 with h|h
    · exact (by omega : a≠5) h.1
    · exact (by omega : a≠6) h.1

/-- Exact current Box193 FA leaf, as in finite1275. -/
def currentFA2039 : Scope := box1160 done1275 (box1160 done1161 pendingFA)

/-- This equality is used only on the actual FA width/high-deficit
window, so no false replacement of the global done1275 scope occurs. -/
theorem fa_guard2039 {a b r:ℕ} (ha:13≤a) (ab:a≤b)
    (high:3*b<deficit a b (smallRankHigh0225 a b r)) :
    currentFA2039 a b r ↔ box1160 done1161 pendingFA a b r := by
  unfold currentFA2039 box1160
  exact and_iff_left (fa_not_done2039 ha ab high)

/-- Recover the literal bounded A-box width from the current leaf's
unchanged ancestry. -/
theorem fa_width2039 {a b r:ℕ} (h:currentFA2039 a b r) :
    13≤a ∧ a≤24 ∧ b≤64 ∧ r≤931 := by
  have base : beyond Unified109.finiteA a b r := h.1.1.1
  have p : Checked60.A a b r := base.1.1.1.1.1.1.1.1.1.1.1
  have q : Checked52.A a b r := p.1.1.1.1
  have z : Checked47.A a b r := q.1.1.1.1.1.1.1.1
  obtain ⟨ha,na,hb,_⟩:=z.1.1
  exact ⟨ha,na,hb,topA1118 base⟩

/-- Connect the guard equivalence to the actual pre-trim FA scope and
actual rank-top window, not an independently approximated enumeration. -/
theorem fa_guard_of_window2039 {a b r:ℕ}
    (p:box1160 done1161 pendingFA a b r)
    (w:literalFiniteWindow0031 a b r) :
    currentFA2039 a b r := by
  have base:beyond Unified109.finiteA a b r := p.1.1
  have cap:=widthA1118 base
  have ha0:13≤a := by
    rcases cap with h|h <;> omega
  obtain ⟨ha,ab,hr,rb,interval,_,_,high⟩:=w
  have eq:= (direct_rank_top_window0711 ha ab hr rb interval).2
  have hi:3*b<deficit a b (smallRankHigh0225 a b r) := by
    unfold deficit
    rw [eq]
    omega
  exact (fa_guard2039 ha0 ab hi).mpr p

#print axioms fa_width2039
#print axioms fa_guard_of_window2039
#print axioms fa_not_ready2039
#print axioms fa_not_done2039
#print axioms fa_guard2039
end RectangularH3.Reduction980
