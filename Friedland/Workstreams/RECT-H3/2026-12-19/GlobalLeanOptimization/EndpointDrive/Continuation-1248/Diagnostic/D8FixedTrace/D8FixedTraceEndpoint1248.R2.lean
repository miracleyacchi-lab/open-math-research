import D8EndpointOneSided1248
import D8TerminalTraceRead1226
import D8FixedTraceData1248

namespace RectangularH3.LowDeficit.BAND.D8Terminal

open Matrix
set_option maxRecDepth 30000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
private abbrev input := case3aD8Input1104
private abbrev cap := case3aD8Cap1104

def archiveDim1248 (j : ℕ) : ℕ := archiveDims1248[j]!

private def readPacked1248 (w i : ℕ) : F := ((w >>> (10*i)) % 1024 : ℕ)

def archiveFresh1248 (s : Fin 375) : Matrix U E F := fun i j =>
  readPacked1248 archiveFreshWords1248[s.val]! (8*i.val+j.val)

private abbrev Vars (j : ℕ) := windowVars (c := 375) (f := 8) cap archiveDim1248 j

def archiveBank1248 (j : ℕ) : Matrix (Vars j) (Fin (archiveDim1248 (j+1))) F :=
  fun k t =>
    let r := match k with
      | .inl old => old.val
      | .inr (s,f) => archiveDim1248 j + 8*(s.val.val-cap j)+f.val
    readPacked1248 archiveBankWords1248[j]! (r*archiveDim1248 (j+1)+t.val)

theorem archiveDim61_1248 : archiveDim1248 61 = 3 := by decide +kernel
theorem archiveDim62_1248 : archiveDim1248 62 = 0 := by decide +kernel

theorem archiveFresh373_1248 : archiveFresh1248 ⟨373,by decide⟩ = fresh373 := by
  ext i j
  exact (by decide +kernel : ∀ (i : U) (j : E), archiveFresh1248 ⟨373,by decide⟩ i j = fresh373 i j) i j

theorem archiveFresh374_1248 : archiveFresh1248 ⟨374,by decide⟩ = fresh374 := by
  ext i j
  exact (by decide +kernel : ∀ (i : U) (j : E), archiveFresh1248 ⟨374,by decide⟩ i j = fresh374 i j) i j

theorem archiveBank60Tail_1248 :
    terminalTail archiveDim1248 archiveBank1248 archiveDim61_1248 = tail60 := by
  ext k t
  exact (by decide +kernel : ∀ (k : E) (t : O),
    terminalTail archiveDim1248 archiveBank1248 archiveDim61_1248 k t = tail60 k t) k t

/-- The full fixed original trace's terminal fields are supplied, leaving only
actual one-sided recovery for the pair, slices, and preterminal windows. -/
theorem grid_13_38_375_of_archived_one_sided_receipts1248
    (hPair : ∀ u : Fin 13 × Fin 38 → F,
      (pairMatrix input.coordX input.coordY).mulVec u = 0 →
      ∃ v, D8WidePair1139.pairBasis.mulVec v = u)
    (hFresh : ∀ (i : Fin 375) (v : U → F),
      (case3aD8C1104 D8WidePair1139.pairBasis (Fin.castLE (by decide : 375≤437) i)).mulVec v = 0 →
      ∃ ξ, (archiveFresh1248 i).mulVec ξ = v)
    (hPrefix : ∀ j < 61, ∀ x : Vars j → F,
      case3aD8Test1104 D8WidePair1139.pairBasis j
        (bandPreRead1104 cap archiveDim1248 j archiveFresh1248
          (bandAllRead1104 cap archiveDim1248 archiveFresh1248 archiveBank1248 j) x) = 0 →
      ∃ z, (archiveBank1248 j).mulVec z = x) :
    GridSpan 13 38 375 437 :=
  grid_13_38_375_of_one_sided_prefix1248 archiveFresh1248 archiveDim1248 archiveBank1248
    hPair hFresh hPrefix archiveDim61_1248 archiveDim62_1248
    archiveFresh373_1248 archiveFresh374_1248 archiveBank60Tail_1248

#print axioms archiveFresh373_1248
#print axioms archiveFresh374_1248
#print axioms archiveBank60Tail_1248
#print axioms grid_13_38_375_of_archived_one_sided_receipts1248
end RectangularH3.LowDeficit.BAND.D8Terminal
