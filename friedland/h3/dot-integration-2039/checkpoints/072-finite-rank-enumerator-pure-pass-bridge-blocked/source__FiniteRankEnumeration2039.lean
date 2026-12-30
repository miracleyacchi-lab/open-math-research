import Lean.Elab.Tactic.Omega

/-! Source-only bounded enumeration arithmetic. No H3 predicate is defined here.
    Lists enumerate rank-window rows, not independent candidate proofs. -/
namespace RectangularH3.DotFiniteCoverage2039

structure RankRow2039 where
  a : Nat
  b : Nat
  r : Nat
  deriving DecidableEq

/-- Inclusive range, empty when the upper endpoint precedes the lower. -/
def closedRange2039 (lo hi : Nat) : List Nat := List.range' lo (hi + 1 - lo)

theorem mem_closedRange2039 {lo hi x : Nat} :
    x ∈ closedRange2039 lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  unfold closedRange2039
  rw [List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨i, hi, hx⟩
    omega
  · rintro ⟨hl, hh⟩
    refine ⟨x-lo, ?_, ?_⟩ <;> omega

/-- Consequences of actual area and high-deficit guards, with the rank cap. -/
def rowRankLow2039 (a b : Nat) : Nat := a*b/2 + 1

def rowRankHigh2039 (cap a b : Nat) : Nat := min cap (a*b - (3*b + 1))

/-- Enumerate each bounded width, then only its necessary rank interval. -/
def numericRows2039 (aLo aHi : Nat) (bCap : Nat → Nat) (rCap : Nat) : List RankRow2039 :=
  (closedRange2039 aLo aHi).flatMap fun a =>
    (closedRange2039 a (bCap a)).flatMap fun b =>
      (closedRange2039 (rowRankLow2039 a b) (rowRankHigh2039 rCap a b)).map
        fun r => ⟨a,b,r⟩

theorem mem_numericRows2039 {aLo aHi rCap a b r : Nat} {bCap : Nat → Nat}
    (haLo : aLo ≤ a) (haHi : a ≤ aHi) (hab : a ≤ b) (hb : b ≤ bCap a)
    (hr : r ≤ rCap) (area : a*b < 2*r) (high : 3*b < a*b-r) :
    (⟨a,b,r⟩ : RankRow2039) ∈ numericRows2039 aLo aHi bCap rCap := by
  have hdiv : a*b/2 < r := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by simpa [Nat.mul_comm] using area)
  have hlow : rowRankLow2039 a b ≤ r := by
    unfold rowRankLow2039
    omega
  have hhigh : r ≤ rowRankHigh2039 rCap a b := by
    unfold rowRankHigh2039
    exact Nat.le_min.mpr ⟨hr,by omega⟩
  unfold numericRows2039
  apply List.mem_flatMap.mpr
  refine ⟨a,mem_closedRange2039.mpr ⟨haLo,haHi⟩,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b,mem_closedRange2039.mpr ⟨hab,hb⟩,?_⟩
  exact List.mem_map.mpr ⟨r,mem_closedRange2039.mpr ⟨hlow,hhigh⟩,rfl⟩

/-- Every emitted row satisfies the exact *numeric* interval conditions.
    This is not a claim that any emitted row belongs to an actual residual. -/
theorem numericRows_bounds2039 {aLo aHi rCap : Nat} {bCap : Nat → Nat}
    {x : RankRow2039} (h : x ∈ numericRows2039 aLo aHi bCap rCap) :
    aLo ≤ x.a ∧ x.a ≤ aHi ∧ x.a ≤ x.b ∧ x.b ≤ bCap x.a ∧
      x.r ≤ rCap ∧ x.a*x.b < 2*x.r ∧ 3*x.b < x.a*x.b-x.r := by
  unfold numericRows2039 at h
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
  obtain ⟨r,hr,hx⟩ := List.mem_map.mp h
  rw [←hx]
  have ha' := mem_closedRange2039.mp ha
  have hb' := mem_closedRange2039.mp hb
  have hr' := mem_closedRange2039.mp hr
  unfold rowRankLow2039 rowRankHigh2039 at hr'
  have hdiv : a*b/2 < r := by omega
  have area : a*b < 2*r := by
    have q := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp hdiv
    simpa [Nat.mul_comm] using q
  have hcap := Nat.le_min.mp hr'.2
  have high : 3*b < a*b-r := by omega
  exact ⟨ha'.1,ha'.2,hb'.1,hb'.2,hcap.1,area,high⟩

/-- Literal FA cap established by the accepted actual width theorem. -/
def numericRowsA2039 : List RankRow2039 := numericRows2039 13 24 (fun _ => 64) 931

/-- Literal FB cap established by the actual Checked47.B → Checked60.B ancestry. -/
def numericRowsB2039 : List RankRow2039 := numericRows2039 25 47 (fun a => min 187 (4*a-1)) 5556

theorem mem_numericRowsA2039 {a b r : Nat} (ha : 13 ≤ a) (na : a ≤ 24)
    (ab : a ≤ b) (hb : b ≤ 64) (hr : r ≤ 931)
    (area : a*b < 2*r) (high : 3*b < a*b-r) :
    (⟨a,b,r⟩ : RankRow2039) ∈ numericRowsA2039 :=
  mem_numericRows2039 ha na ab hb hr area high

theorem mem_numericRowsB2039 {a b r : Nat} (ha : 25 ≤ a) (na : a ≤ 47)
    (ab : a ≤ b) (ratio : b < 4*a) (hb : b ≤ 187) (hr : r ≤ 5556)
    (area : a*b < 2*r) (high : 3*b < a*b-r) :
    (⟨a,b,r⟩ : RankRow2039) ∈ numericRowsB2039 := by
  apply mem_numericRows2039 ha na ab ?_ hr area high
  exact Nat.le_min.mpr ⟨hb,by omega⟩

end RectangularH3.DotFiniteCoverage2039
