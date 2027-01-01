import U2Stage19
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
open GeminiU2
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
variable {a b c d e j l : ℕ}

/-- The cut lemma works for every such j. Keep the best choice available
    even if neither of the two generic marks gives the optimal test. -/
def affordable (a b e l d j : ℕ) : Prop :=
  19 ≤ j ∧ 13*j ≤ b ∧ 8*j ≤ a ∧ j*j+2 ≤ e+j ∧
    (b-j)*(e*e) ≤ (j+1)*(b-2*j)*d*l

theorem chooseAny (st : Strict a b c) (dp : 0 < d)
    (he : deficit a b c = L a b + d) (sm : 15*d < L a b)
    (ok : affordable a b (deficit a b c) (L a b) d j) :
    Bank29.Accept89 a b c j := by
  obtain ⟨hj,jb,ja,j2,sh⟩ := ok
  have ab := st.ordered₁
  have hl : L a b + 2 = a+b := by unfold L; omega
  obtain ⟨sum,cost,vol⟩ := Reduction980.volume (c:=c) st.first ab (by omega)
  have fit := feasible ja jb hj (show b≤deficit a b c by omega) (by omega) j2
  have pr : deficit a b c * deficit a b c ≤ (j+1)*d*L a b := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b-j by omega)
    refine sh.trans ?_
    have w := Nat.mul_le_mul_right (L a b) (Nat.mul_le_mul_right d
      (Nat.mul_le_mul_left (j+1) (show b-2*j ≤ b-j by omega)))
    nlinarith only [w]
  have jk : (j+1)*L a b ≤ expected a b c := by
    have t := Nat.mul_le_mul_left (j+1) (show L a b ≤ 2*b by omega)
    have w := Nat.mul_le_mul_right b (show (j+1)*2+3 ≤ a by omega)
    rw [Nat.add_mul,Nat.mul_assoc] at w
    omega
  have rm : deficit a b c * deficit a b c ≤ expected a b c * min d (L a b) := by
    rw [Nat.min_eq_left (show d ≤ L a b by omega)]
    apply Nat.le_trans pr
    rw [Nat.mul_right_comm (j+1) d (L a b)]
    exact Nat.mul_le_mul_right d jk
  have ec : L a b < c := by
    have bound := Nat.mul_le_mul_right b (show 6 ≤ a by omega)
    by_contra! low
    have t := Nat.mul_le_mul_left (deficit a b c+1) (show c+L a b ≤ 2*L a b by omega)
    have v := Nat.mul_le_mul_right (L a b) (show (deficit a b c+1)*2 ≤ a*b by omega)
    rw [Nat.mul_assoc] at v
    omega
  have mass : deficit a b c ≤ (j+1)*(L a b-(j+1)+1) := by
    have t := Nat.mul_le_mul_right (L a b-(j+1)+1) (show 6 ≤ j+1 by omega)
    omega
  have room : deficit a b c+((j+1)+1) ≤ expected a b c := by
    have t := Nat.mul_le_mul_right (L a b) (show 6 ≤ j+1 by omega)
    omega
  refine ⟨by omega,by omega,hall_iff.mp fit,.inr ?_⟩
  refine ⟨by omega,by omega,by omega,ec,by omega,room,mass,?_⟩
  intro i
  rw [← show b-(j+1)+1=b-j by omega,←show b-2*(j+1)+2=b-2*j by omega] at sh
  exact SmallV89.cut723 (k:=j+1) (by omega) ec dp he cost (by omega) (by omega) rm pr sh i.isLt

theorem mark87 (ab : a ≤ b) (hb : b < 3500) (hl : l+2 = a+b)
    (he : e = l+87) (gap : 87 ≤ e/87+6) : affordable a b e l 87 84 := by
  have ub : e*e ≤ 7083*7083 := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨by decide,by omega,by omega,by omega,?_⟩
  have m := Nat.mul_le_mul_left (b-84) ub
  have n := Nat.mul_le_mul_left ((84+1)*(b-2*84)*87) (show 6960 ≤ l by omega)
  refine m.trans (le_trans ?_ n)
  omega

theorem shortD (ab : a ≤ b) (ha : 5*b ≤ 16*a) (hb : 70 ≤ b) (top : b ≤ 500)
    (hl : l+2 = a+b) (bd : Core.Bounds986 a b d l) : d ≤ 86 := by
  by_cases h : 329 ≤ b
  · have := bd 14 (by decide) (by omega) (by omega)
    omega
  by_cases k : 175 ≤ b
  · have := bd 10 (by decide) (by omega) (by omega)
    omega
  have := bd 6 (by decide) (by omega) (by omega)
  omega

theorem longD (ab : a ≤ b) (big : 2*b < 3*a) (hb : 501 ≤ b) (hi : b < 3500)
    (hl : l+2 = a+b) (he : e = l+d) (dp : 2 ≤ d) (sq : e < d*d)
    (gap : d ≤ e/d+6) (no : ¬ affordable a b e l d 84) : 30 ≤ d ∧ d ≤ 86 := by
  have low : 30 ≤ d := by
    by_contra! fail
    have m := Nat.mul_le_mul_right d (show d ≤ 29 by omega)
    omega
  have top : d ≤ 87 := by
    by_contra! fail
    have m := Nat.mul_le_mul_right d (show 88 ≤ d by omega)
    have n := Nat.mul_le_mul_right d gap
    have h := Nat.div_mul_le_self e d
    rw [add_mul] at n
    omega
  refine ⟨low,?_⟩
  by_contra! fail
  obtain rfl : d=87 := by omega
  exact no (mark87 ab hi hl he gap)
#print axioms chooseAny
#print axioms shortD
#print axioms longD
end RectangularH3.U2Jan

namespace RectangularH3.U2Jan
open GeminiU2
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c : ℕ}

def newDiagonal (a b c : ℕ) : Prop :=
  let d := deficit a b c - L a b
  diagonal a b c ∧ d ≤ 86 ∧ (501 ≤ b → 30 ≤ d) ∧
    (15*d < L a b → ∀ j, ¬affordable a b (deficit a b c) (L a b) d j)

theorem tighten (st : Strict a b c) (h : P a b c) (p : diagonal a b c) :
    newDiagonal a b c := by
  have hl : L a b+2 = a+b := by have := st.first; unfold L; omega
  have ab := st.ordered₁
  obtain ⟨dp,eq,sq,bd,_⟩ := facts h
  let d := deficit a b c - L a b
  have no (sm : 15*d < L a b) (j : ℕ) (yes : affordable a b (deficit a b c) (L a b) d j) : False :=
    (fromS (firstFacts h).1).2.2.1 (.inr ⟨j,chooseAny st (by omega : 0 < d) eq sm yes⟩)
  refine ⟨p,?_,?_,no⟩
  · obtain ⟨_,hb,asp,_,_,_,_,shorter|⟨big,hi,rat,sm,_,gap⟩⟩ := p
    · exact shortD ab asp hb shorter hl bd
    exact (longD ab rat big (by omega) hl eq dp sq gap (no sm 84)).2
  intro big
  obtain ⟨_,_,_,_,_,_,_,shorter|⟨_,hi,rat,sm,_,gap⟩⟩ := p
  · omega
  exact (longD ab rat big (by omega) hl eq dp sq gap (no sm 84)).1

/-- Pointwise form of the earlier port reductions, retaining the witness
    when the format is removed. -/
theorem pass (st : Strict a b c) (h : P a b c)
    (top : c = smallRankHigh0225 a b (expected a b c)) (edge : L a b+5 ≤ c) :
    GridSpan a b c (expected a b c) ∨ base a b c := by
  by_cases high : activeHigherAA a b c
  · exact .inl (validHigherAA st edge high)
  by_cases mid : mid1293 a b c
  · exact .inl (ClaudeU2.mid st mid)
  by_cases more : more1315 a b c
  · exact .inl (ClaudeU2.ready st more)
  by_cases p : ClaudeU2.band5 a b c
  · left
    obtain ⟨rfl,hd,lo,hi⟩ := p
    have eq : deficit 5 b c = L 5 b + (deficit 5 b c-L 5 b) :=
      (Nat.add_sub_of_le (by omega)).symm
    exact SmallW.Raw.ClaudeP3.closeTop ⟨ClaudeU2.g01,SmallW.Raw.ClaudeP3.g02,
      SmallW.Raw.ClaudeP3.g03,SmallW.Raw.ClaudeP3.g04,SmallW.Raw.ClaudeP3.g05,
      SmallW.Raw.ClaudeP3.g06,SmallW.Raw.ClaudeP3.g07,SmallW.Raw.ClaudeP3.g08⟩ st eq hd lo hi top
  by_cases q : ClaudeU2.band1325 a b c
  · exact .inl (ClaudeU2.grid1325 st q)
  by_cases m : ClaudeU2.bandModel a b c
  · exact .inl (ClaudeU2.gridModel st m)
  exact .inr ⟨⟨⟨⟨⟨⟨h,high⟩,mid⟩,more⟩,p⟩,q⟩,m⟩

def bounded (a b c : ℕ) : Prop :=
  b ≤ 3499 ∧ (short a b c ∨ sevenEdge a b c ∨ newDiagonal a b c)

theorem alternatives (st : Strict a b c) (h : P a b c)
    (top : c = smallRankHigh0225 a b (expected a b c))
    (cap : deficit a b c ≤ 3*b) (edge : L a b+5 ≤ c) :
    GridSpan a b c (expected a b c) ∨
    (base a b c ∧ (central a b c ∨ bounded a b c)) := by
  rcases pass st h top edge with g|hp
  · exact .inl g
  refine .inr ⟨hp,?_⟩
  rcases splitBase st hp cap edge with s|u|v|z
  · exact .inr ⟨by unfold short at s; omega,.inl s⟩
  · exact .inl u
  · exact .inr ⟨by have := v.2.2.1; omega,.inr (.inl v)⟩
  have bound : b ≤ 3499 := by
    obtain ⟨_,_,_,_,_,_,_,small|⟨_,hi,_⟩⟩ := z <;> omega
  exact .inr ⟨bound,.inr (.inr (tighten st h z))⟩

/-- Direct unconditional coverage of the entire unbounded noncentral part.
    None of the twelve exclusions or the hard predicate is needed here. -/
theorem outsideCentral (st : Strict a b c) (h : P a b c)
    (top : c = smallRankHigh0225 a b (expected a b c))
    (cap : deficit a b c ≤ 3*b) (edge : L a b+5 ≤ c)
    (high : 3500 ≤ b) (away : ¬central a b c) :
    GridSpan a b c (expected a b c) := by
  rcases alternatives st h top cap edge with g|⟨_,centre|⟨small,_⟩⟩
  · exact g
  · exact False.elim (away centre)
  omega

theorem unboundedPort :
    secondPort1113 (onBand (after1267 S) (fun a b c => 3500 ≤ b ∧ ¬ central a b c)) := by
  intro a b c st g cap edge _ _ _ _ _ _ _ _ _ _ _ _ _
  exact outsideCentral st g.1.1 g.2 cap edge g.1.2.1 g.1.2.2

/-- The two remaining ports are disjoint, and the second has b ≤ 3499. -/
def finitePart : Scope := fun a b c => bounded a b c ∧ ¬central a b c

theorem u2_exact :
    secondPort1113 (after1267 S) ↔
    secondPort1113 (onBand base central) ∧ secondPort1113 (onBand base finitePart) := by
  constructor
  · intro h
    exact ⟨fun st g => h st ⟨project g.1.1,g.2⟩,fun st g => h st ⟨project g.1.1,g.2⟩⟩
  rintro ⟨cent,fin⟩ a b c st g cap edge
  rcases alternatives st g.1 g.2 cap edge with grid|⟨hp,cut⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact grid
  by_cases p : central a b c
  · exact cent st ⟨⟨hp,p⟩,g.2⟩ cap edge
  exact fin st ⟨⟨hp,cut.resolve_left p,p⟩,g.2⟩ cap edge

#print axioms tighten
#print axioms pass
#print axioms outsideCentral
#print axioms unboundedPort
#print axioms u2_exact
end RectangularH3.U2Jan
