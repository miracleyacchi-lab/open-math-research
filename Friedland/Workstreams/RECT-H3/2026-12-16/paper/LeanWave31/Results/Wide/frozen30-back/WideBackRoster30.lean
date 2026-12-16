import WideBack2S30A0
import WideBack3S30A0

/-! The low-density complement, usable in either orientation.
The two smallest nonintegral third-rates use a longer certified seed window.
The consequent width ≥300 in that case will be derived, not assumed. -/
namespace RectangularH3.Wide29

def start30 (q p : Nat) : Nat := if q=3 ∧ p≤5 then 300 else 65

def backTests (a q p : Nat) : Bool :=
  decide (q<p ∧ 2*p ≤ q*a ∧ p%q ≠ 0)

def backRows (q : Nat) : List Rate :=
  (List.range 12).flatMap fun i =>
    let a := i+13
    ((List.range (q*a+1)).filter (backTests a q)).map (fun p => (a,q,p,start30 q p))

theorem backHit {a q p : Nat} (rows : Records (backRows q)) (ha : 13≤a) (ha' : a≤24)
    (hl : q<p) (hu : 2*p≤q*a) (hm : p%q≠0) :
    Record a q p (start30 q p) := by
  apply rows.one
  apply List.mem_flatMap.mpr
  refine ⟨a-13,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel ha]
  apply List.mem_map.mpr
  exact ⟨p,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
    by simp [backTests,hl,hu,hm]⟩,rfl⟩

private theorem reverseRows {l : List Rate} (H : Records l) : Records l.reverse := by
  induction H with
  | nil => exact .nil
  | cons a q p v l r _ ih =>
    rw [List.reverse_cons]
    exact ih.append (.cons a q p v [] r .nil)

set_option maxHeartbeats 8500000
set_option maxRecDepth 64000

theorem backCards : (backRows 2).length = 102 ∧ (backRows 3).length = 198 := by
  decide +kernel

theorem backTwos : Records (backRows 2) := by
  rw [show backRows 2 = WideBack2S30A0Keys.reverse by decide +kernel]
  exact reverseRows WideBack2S30A0Proof

theorem backThrees : Records (backRows 3) := by
  rw [show backRows 3 = WideBack3S30A0Keys.reverse by decide +kernel]
  exact reverseRows WideBack3S30A0Proof

#print axioms backHit
#print axioms backCards
#print axioms backTwos
#print axioms backThrees
end RectangularH3.Wide29
