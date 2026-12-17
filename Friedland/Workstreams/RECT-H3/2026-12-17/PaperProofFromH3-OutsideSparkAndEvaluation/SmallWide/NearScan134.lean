import NearHeadRange134

/-! The common-shift gate can be tested by two scalar extrema rather
than comparing every pair of lower/upper intervals. -/
namespace RectangularH3.SmallWide.Near134
open RectangularH3.SmallWide.Near133 RectangularH3.EarlyTransport46 Finset
open scoped BigOperators Nat

theorem extrema_test {n : ℕ} (lower upper : Fin (n+1) → ℤ) :
    ((Finset.univ.image lower).max' (Finset.univ_nonempty.image _) ≤
      (Finset.univ.image upper).min' (Finset.univ_nonempty.image _)) ↔
        ∀ i j, lower i≤upper j := by
  constructor
  · intro h i j
    exact (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans
      (h.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  · intro h
    have hm := Finset.max'_mem (Finset.univ.image lower) (Finset.univ_nonempty.image _)
    have hn := Finset.min'_mem (Finset.univ.image upper) (Finset.univ_nonempty.image _)
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hn
    rw [← hi,← hj]
    exact h i j

def testLo {n b c : ℕ} (off : Fin (n+1)) (i : Fin (n+1)) : ℤ :=
  2-inclusivePrefix (delta (n+1) b c off) i

def testHi {n b c : ℕ} (off : Fin (n+1)) (i : Fin (n+1)) : ℤ :=
  ((owners (n+1) b c i*degree (n+1) b c i : ℕ):ℤ)-2-inclusivePrefix (delta (n+1) b c off) i

def testIntersection {n b c : ℕ} (off : Fin (n+1)) : Bool :=
  decide ((Finset.univ.image (testLo (b:=b) (c:=c) off)).max' (Finset.univ_nonempty.image _) ≤
    (Finset.univ.image (testHi (b:=b) (c:=c) off)).min' (Finset.univ_nonempty.image _))

theorem testIntersection_iff {n b c : ℕ} (off : Fin (n+1)) :
    testIntersection (b:=b) (c:=c) off = true ↔
      ∀ i j, 2-inclusivePrefix (delta (n+1) b c off) i ≤
        ((owners (n+1) b c j*degree (n+1) b c j : ℕ):ℤ)-2-
          inclusivePrefix (delta (n+1) b c off) j := by
  rw [testIntersection,decide_eq_true_eq,extrema_test]
  rfl

def pointwisePure (a b c : ℕ) (off i : Fin a) : Prop :=
  2≤degree a b c i ∧ degree a b c i+2≤roomMin a b c off i ∧
    2*degree a b c i+3≤owners a b c i ∧
    (owners a b c i-(2*degree a b c i+3)) ⌈/⌉ (roomMin a b c off i) ≤
      (owners a b c i-(2*degree a b c i+3))/(degree a b c i+1) ∧
    owners a b c (firstSource (finCycle off) i)+
      owners a b c (secondSource (finRotate a) (finCycle off) i)+slacks a b c i+
      slots a b c i*height (d:=degree a b c) (finRotate a) (finCycle off) i ≤
    N (r:=rank a b c) (M:=owners a b c) (finRotate a) i

instance (a b c : ℕ) (off i : Fin a) : Decidable (pointwisePure a b c off i) := by
  unfold pointwisePure
  infer_instance

def scanPure {n : ℕ} (b c : ℕ) (off : Fin (n+1)) : Bool :=
  decide (2≤off.val ∧ off.val+2≤n+1 ∧ ∀ i, pointwisePure (n+1) b c off i) &&
    testIntersection (b:=b) (c:=c) off

theorem scanPure_iff {n b c : ℕ} (off : Fin (n+1)) :
    scanPure b c off = true ↔ PureGate (n+1) b c off := by
  simp only [scanPure,Bool.and_eq_true,decide_eq_true_eq,testIntersection_iff]
  constructor
  · rintro ⟨⟨hlo,hhi,h⟩,hs⟩
    exact ⟨hlo,hhi,fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2.1,
      fun i => (h i).2.2.2.1,hs,fun i => (h i).2.2.2.2⟩
  · intro h
    exact ⟨⟨h.shiftLo,h.shiftHi,fun i => ⟨h.depth i,h.width i,h.reserve i,h.fill i,h.margin i⟩⟩,h.intersection⟩

/-- Deterministic complete offset selection for the pure branch only.
Failure says nothing about the other NEAR12 branches or H3 itself. -/
def selectPure {n : ℕ} (b c : ℕ) : Option (Fin (n+1)) :=
  List.finRange (n+1) |>.find? (scanPure b c)

theorem selectPure_some {n b c : ℕ} {off : Fin (n+1)}
    (h : selectPure b c = some off) : PureGate (n+1) b c off := by
  exact (scanPure_iff off).mp (List.find?_some h)

theorem selectPure_none {n b c : ℕ} :
    (selectPure (n:=n) b c = none) ↔ ¬∃ off : Fin (n+1), PureGate (n+1) b c off := by
  simp only [selectPure,List.find?_eq_none,List.mem_finRange,true_implies, ← scanPure_iff]
  exact ⟨fun h ⟨i,hi⟩ => h i hi, fun h i hi => h ⟨i,hi⟩⟩

/-- A successful exact arithmetic selection, and the paper band alone,
provide a fixed integer-grid witness at the original expected rank. -/
theorem grid_of_selectPure {n b c : ℕ}
    (ha : 12≤n+1) (hb : 65≤b)
    (hc₁ : ((n+1)+b-2)+5≤c) (hc₂ : c+6≤2*((n+1)+b-2))
    {off : Fin (n+1)} (h : selectPure b c = some off) :
    GridSpan (n+1) b c (expected (n+1) b c) :=
  grid_of_near_pure_gate ha hb hc₁ hc₂ off (selectPure_some h)

#print axioms scanPure_iff
#print axioms selectPure_some
#print axioms selectPure_none
#print axioms grid_of_selectPure
end RectangularH3.SmallWide.Near134
