import SeedFamily
import SegmentedFrontier
import SparseGrid7
import SparseGrid9
import SparseGrid11
import PureCoordinates

/-! Standalone square target. All 61 arithmetic formats are checked
against the original finite-width reduction, without rectangular proof imports. -/
namespace ResearchVerification.Friedland.SquareH2.Square61
open SquareWidthAnchors Additional Collected PivotWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 6500000

def retained (j : Fin 42) : Fin 45 :=
  ⟨if j.val < 18 then j.val else if j.val < 28 then j.val+1
    else if j.val < 34 then j.val+2 else j.val+3,by split_ifs <;> omega⟩

theorem all_positions : ∀ i : Fin 45,
    i=18 ∨ i=29 ∨ i=36 ∨ ∃ j,retained j=i := by decide +kernel

theorem exact_positions : ∀ i j,retained i=retained j → i=j := by decide +kernel

def small42 : Prop :=
  ∀ j : Fin 42, BoundedSquare (nextPair (smallIndex (retained j))).1
    (nextPair (smallIndex (retained j))).2

theorem grid_reduction : smallTarget ↔ small42 := by
  refine ⟨fun h j => h (retained j),?_⟩
  intro h i
  rcases all_positions i with rfl | rfl | rfl | ⟨j,rfl⟩
  · rw [show nextPair (smallIndex 18)=(9,217) by decide +kernel]
    exact SparseCell7.square
  · rw [show nextPair (smallIndex 29)=(13,781) by decide +kernel]
    exact SparseCell11.square
  · rw [show nextPair (smallIndex 36)=(11,441) by decide +kernel]
    exact SparseCell9.square
  · exact h j

def afterPure (j : Fin 40) : Fin 42 :=
  ⟨if j.val < 31 then j.val else if j.val < 37 then j.val+1 else j.val+2,
    by split_ifs <;> omega⟩

theorem pure_positions : ∀ i : Fin 42, i=31 ∨ i=38 ∨ ∃ j,afterPure j=i := by decide +kernel
theorem pure_inj : ∀ i j,afterPure i=afterPure j → i=j := by decide +kernel

def small40 : Prop :=
  ∀ j : Fin 40, BoundedSquare (nextPair (smallIndex (retained (afterPure j)))).1
    (nextPair (smallIndex (retained (afterPure j)))).2

theorem pure_reduction : small42 ↔ small40 := by
  refine ⟨fun h j => h (afterPure j),?_⟩
  intro h i
  rcases pure_positions i with rfl | rfl | ⟨j,rfl⟩
  · rw [show nextPair (smallIndex (retained 31))=(11,36) by decide +kernel]
    exact PureSlices.pure11
  · rw [show nextPair (smallIndex (retained 38))=(13,55) by decide +kernel]
    exact PureSlices.pure13
  · exact h j


theorem square_iff :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 ↔
      small40 ∧ highTarget :=
  remaining.trans (and_congr (grid_reduction.trans pure_reduction) Iff.rfl)

structure Format where
  a : ℕ
  m : ℕ
  q : ℕ
  h : ℕ
  k : ℕ
  n : ℕ
  r : ℕ
  seed : ℕ

def table : Array Format := #[
  ⟨23,26,9,8,6,1,139,20492175⟩,
  ⟨21,23,8,7,3,1,117,20472064⟩,
  ⟨23,24,8,8,8,1,147,20492101⟩,
  ⟨21,26,9,8,11,1,107,20472175⟩,
  ⟨22,25,8,9,21,1,128,20482138⟩,
  ⟨18,26,9,8,17,1,68,20442175⟩,
  ⟨23,23,7,9,21,1,153,20492064⟩,
  ⟨15,26,10,6,6,1,39,20412175⟩,
  ⟨20,21,7,7,7,1,108,20461990⟩,
  ⟨18,21,7,7,11,1,80,20441990⟩,
  ⟨18,28,10,8,16,1,64,20442249⟩,
  ⟨17,35,14,7,7,1,45,20432508⟩,
  ⟨19,23,8,7,8,1,89,20452064⟩,
  ⟨22,26,9,8,9,1,124,20482175⟩,
  ⟨20,20,6,8,18,1,112,20461953⟩,
  ⟨20,34,13,8,9,1,76,20462471⟩,
  ⟨14,22,8,6,9,1,36,20402027⟩,
  ⟨12,71,33,5,2,3,8,20383840⟩,
  ⟨12,45,20,5,3,2,12,20382878⟩,
  ⟨12,46,20,6,9,3,12,20382915⟩,
  ⟨14,21,8,5,3,1,40,20401990⟩,
  ⟨14,23,9,5,2,1,36,20402064⟩,
  ⟨12,70,32,6,8,4,8,20383803⟩,
  ⟨14,26,10,6,8,1,32,20402175⟩,
  ⟨12,33,14,5,4,2,16,20382434⟩,
  ⟨10,76,36,4,1,4,4,20364025⟩,
  ⟨12,25,10,5,5,1,20,20382138⟩,
  ⟨12,26,10,6,11,2,20,20382175⟩,
  ⟨16,20,7,6,7,1,60,20421953⟩,
  ⟨10,36,16,4,2,2,8,20362545⟩,
  ⟨10,77,36,5,6,5,4,20364062⟩,
  ⟨10,37,16,5,7,3,8,20362582⟩,
  ⟨12,146,70,6,7,8,4,20386615⟩,
  ⟨10,24,10,4,3,2,12,20362101⟩,
  ⟨12,34,14,6,10,2,16,20382471⟩,
  ⟨12,145,70,5,1,6,4,20386578⟩,
  ⟨8,34,15,4,5,3,4,20342471⟩,
  ⟨8,33,15,3,1,2,4,20342434⟩,
  ⟨9,41,18,5,8,4,5,2952791758⟩,
  ⟨11,23,9,5,7,2,17,3066598342⟩,
  ⟨11,31,13,5,6,2,13,304456387⟩,
  ⟨11,60,27,6,10,4,7,1459857227⟩,
  ⟨11,144,69,6,9,9,3,2406309780⟩,
  ⟨13,24,9,6,10,1,27,4019607050⟩,
  ⟨13,30,12,6,9,2,23,3111154075⟩,
  ⟨13,36,15,6,8,2,19,269819492⟩,
  ⟨13,48,21,6,7,2,15,1165064832⟩,
  ⟨13,83,38,7,12,5,9,655993609⟩,
  ⟨13,153,73,7,11,8,5,901481427⟩,
  ⟨9,28,12,4,4,2,7,725928513⟩,
  ⟨9,70,33,4,3,5,3,252336583⟩,
  ⟨11,26,11,4,1,1,15,2446325403⟩,
  ⟨11,45,20,5,5,3,9,1232057405⟩,
  ⟨11,85,40,5,4,5,5,3516777530⟩,
  ⟨13,23,9,5,4,1,29,137394327⟩,
  ⟨13,27,11,5,3,1,25,2158318328⟩,
  ⟨13,33,14,5,2,2,21,3788843805⟩,
  ⟨13,41,18,5,1,2,17,578705686⟩,
  ⟨13,66,30,6,6,3,11,2845732100⟩,
  ⟨13,108,51,6,5,5,7,2519981323⟩,
  ⟨13,258,126,6,4,11,3,2602023430⟩]

def spec (i : Fin 61) : Format := table[i.val]?.getD ⟨0,0,0,0,0,0,0,0⟩
def shape (i : Fin 61) := ((spec i).a,(spec i).m)
def legal (f : Format) : Prop :=
  2≤f.a ∧ f.m=f.q*2+f.h ∧ expected f.a f.m=f.q*f.a+f.k ∧
  0<f.n ∧ f.k≤f.a ∧ f.n≤f.q
instance (f : Format) : Decidable (legal f) := by unfold legal;infer_instance

theorem dimensions : ∀ i,legal (spec i) := by decide +kernel
theorem totals :
    ((table.map Format.q).toList.sum=1300) ∧
    ((table.map Format.n).toList.sum=157) := by decide +kernel
def required (i : Fin 61) : Prop :=
  let f := spec i
  let p := (dimensions i).2.2.2
  SeedMinors f.a f.q f.h f.k f.n f.r f.seed p.1 p.2.1 p.2.2

theorem at_width (i : Fin 61) (h : required i) :
    BoundedSquare (shape i).1 (shape i).2 := by
  obtain ⟨ha,hm,hr,hn,hk,hnq⟩ := dimensions i
  exact bounded_seed _ _ _ _ _ _ (spec i).r (spec i).seed ha hm hr hn hk hnq h

def smallMap (j : Fin 40) : Fin 61 :=
  ((#[17,18,19,22,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] : Array (Fin 61))[j.val]?).getD 0

theorem smallMatch : ∀ j : Fin 40,nextPair (smallIndex (retained (afterPure j)))=shape (smallMap j) := by decide +kernel

def highMap (j : Fin 21) : Fin 61 :=
  ((#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21,23,28] : Array (Fin 61))[j.val]?).getD 0

theorem highMatch : ∀ j : Fin 21,nextPair (highIndex j)=shape (highMap j) := by decide +kernel


theorem square_from_minors (cert : ∀ i, required i) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 := by
  apply square_iff.mpr
  constructor
  · intro j
    rw [smallMatch]
    exact at_width _ (cert _)
  · intro j
    rw [highMatch]
    exact at_width _ (cert _)
#print axioms square_iff
#print axioms dimensions
#print axioms totals
#print axioms smallMatch
#print axioms highMatch
#print axioms square_from_minors
end ResearchVerification.Friedland.SquareH2.Square61
