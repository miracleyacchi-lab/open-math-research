import ElevenComplexMinors
import ElevenOrderedRanks

namespace RectangularH3.ElevenCore

def literalMatrixComplex (n h m k : ℕ) (diag : Bool) :=
  (literalMatrixInt n h m k diag).map (Int.castRingHom ℂ)

theorem complex_full_kernel_of_minor
    (n h m k N : ℕ) (diag : Bool) (selected : List ℕ)
    (e : Fin N ≃ Unknown n h m) (pick : Fin N → Row n h m k)
    (hm : concreteMinorInt n h m k N diag selected =
      (fun i j => literalMatrixInt n h m k diag (pick i) (e j)))
    (hk : ∀ z : Fin N → ℂ,
      ((concreteMinorInt n h m k N diag selected).map
        (Int.castRingHom ℂ)).mulVec z = 0 → z = 0)
    (z : Unknown n h m → ℂ)
    (hz : (literalMatrixComplex n h m k diag).mulVec z = 0) : z = 0 := by
  have hs : ((concreteMinorInt n h m k N diag selected).map
      (Int.castRingHom ℂ)).mulVec (fun i => z (e i)) = 0 := by
    rw [hm]
    exact selected_reindexed_zero (literalMatrixComplex n h m k diag) e pick z hz
  have hzero := hk _ hs
  funext p
  obtain ⟨i, hi⟩ := e.surjective p
  have hh := congrFun hzero i
  change z (e i) = 0 at hh
  simpa [hi] using hh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match0 :
    concreteMinorInt 1 3 1 3 40 false selectedRows0 =
      (fun a b => literalMatrixInt 1 3 1 3 false (pick0 a) (columnAt0 b)) := by
  decide +kernel

theorem complexOrdered0_kernel (z : Unknown 1 3 1 → ℂ)
    (hz : (literalMatrixComplex 1 3 1 3 false).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv0 pick0
    integer_minor_match0 actualComplexMinor0_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match1 :
    concreteMinorInt 1 3 1 3 40 true selectedRows1 =
      (fun a b => literalMatrixInt 1 3 1 3 true (pick1 a) (columnAt1 b)) := by
  decide +kernel

theorem complexOrdered1_kernel (z : Unknown 1 3 1 → ℂ)
    (hz : (literalMatrixComplex 1 3 1 3 true).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv1 pick1
    integer_minor_match1 actualComplexMinor1_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match2 :
    concreteMinorInt 1 3 3 10 120 false selectedRows2 =
      (fun a b => literalMatrixInt 1 3 3 10 false (pick2 a) (columnAt2 b)) := by
  decide +kernel

theorem complexOrdered2_kernel (z : Unknown 1 3 3 → ℂ)
    (hz : (literalMatrixComplex 1 3 3 10 false).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv2 pick2
    integer_minor_match2 actualComplexMinor2_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match3 :
    concreteMinorInt 3 10 1 3 112 false selectedRows3 =
      (fun a b => literalMatrixInt 3 10 1 3 false (pick3 a) (columnAt3 b)) := by
  decide +kernel

theorem complexOrdered3_kernel (z : Unknown 3 10 1 → ℂ)
    (hz : (literalMatrixComplex 3 10 1 3 false).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv3 pick3
    integer_minor_match3 actualComplexMinor3_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match4 :
    concreteMinorInt 3 10 3 10 336 false selectedRows4 =
      (fun a b => literalMatrixInt 3 10 3 10 false (pick4 a) (columnAt4 b)) := by
  decide +kernel

theorem complexOrdered4_kernel (z : Unknown 3 10 3 → ℂ)
    (hz : (literalMatrixComplex 3 10 3 10 false).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv4 pick4
    integer_minor_match4 actualComplexMinor4_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match5 :
    concreteMinorInt 3 10 3 10 336 true selectedRows5 =
      (fun a b => literalMatrixInt 3 10 3 10 true (pick5 a) (columnAt5 b)) := by
  decide +kernel

theorem complexOrdered5_kernel (z : Unknown 3 10 3 → ℂ)
    (hz : (literalMatrixComplex 3 10 3 10 true).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv5 pick5
    integer_minor_match5 actualComplexMinor5_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match6 :
    concreteMinorInt 3 10 2 7 224 false selectedRows6 =
      (fun a b => literalMatrixInt 3 10 2 7 false (pick6 a) (columnAt6 b)) := by
  decide +kernel

theorem complexOrdered6_kernel (z : Unknown 3 10 2 → ℂ)
    (hz : (literalMatrixComplex 3 10 2 7 false).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv6 pick6
    integer_minor_match6 actualComplexMinor6_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match7 :
    concreteMinorInt 2 7 3 10 216 false selectedRows7 =
      (fun a b => literalMatrixInt 2 7 3 10 false (pick7 a) (columnAt7 b)) := by
  decide +kernel

theorem complexOrdered7_kernel (z : Unknown 2 7 3 → ℂ)
    (hz : (literalMatrixComplex 2 7 3 10 false).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv7 pick7
    integer_minor_match7 actualComplexMinor7_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match8 :
    concreteMinorInt 2 7 2 7 144 false selectedRows8 =
      (fun a b => literalMatrixInt 2 7 2 7 false (pick8 a) (columnAt8 b)) := by
  decide +kernel

theorem complexOrdered8_kernel (z : Unknown 2 7 2 → ℂ)
    (hz : (literalMatrixComplex 2 7 2 7 false).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv8 pick8
    integer_minor_match8 actualComplexMinor8_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match9 :
    concreteMinorInt 2 7 2 7 144 true selectedRows9 =
      (fun a b => literalMatrixInt 2 7 2 7 true (pick9 a) (columnAt9 b)) := by
  decide +kernel

theorem complexOrdered9_kernel (z : Unknown 2 7 2 → ℂ)
    (hz : (literalMatrixComplex 2 7 2 7 true).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv9 pick9
    integer_minor_match9 actualComplexMinor9_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match10 :
    concreteMinorInt 2 7 3 11 216 false selectedRows10 =
      (fun a b => literalMatrixInt 2 7 3 11 false (pick10 a) (columnAt10 b)) := by
  decide +kernel

theorem complexOrdered10_kernel (z : Unknown 2 7 3 → ℂ)
    (hz : (literalMatrixComplex 2 7 3 11 false).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv10 pick10
    integer_minor_match10 actualComplexMinor10_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match11 :
    concreteMinorInt 3 11 2 7 208 false selectedRows11 =
      (fun a b => literalMatrixInt 3 11 2 7 false (pick11 a) (columnAt11 b)) := by
  decide +kernel

theorem complexOrdered11_kernel (z : Unknown 3 11 2 → ℂ)
    (hz : (literalMatrixComplex 3 11 2 7 false).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv11 pick11
    integer_minor_match11 actualComplexMinor11_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match12 :
    concreteMinorInt 3 11 3 11 312 false selectedRows12 =
      (fun a b => literalMatrixInt 3 11 3 11 false (pick12 a) (columnAt12 b)) := by
  decide +kernel

theorem complexOrdered12_kernel (z : Unknown 3 11 3 → ℂ)
    (hz : (literalMatrixComplex 3 11 3 11 false).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv12 pick12
    integer_minor_match12 actualComplexMinor12_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match13 :
    concreteMinorInt 3 11 3 11 312 true selectedRows13 =
      (fun a b => literalMatrixInt 3 11 3 11 true (pick13 a) (columnAt13 b)) := by
  decide +kernel

theorem complexOrdered13_kernel (z : Unknown 3 11 3 → ℂ)
    (hz : (literalMatrixComplex 3 11 3 11 true).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv13 pick13
    integer_minor_match13 actualComplexMinor13_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match14 :
    concreteMinorInt 3 11 1 4 104 false selectedRows14 =
      (fun a b => literalMatrixInt 3 11 1 4 false (pick14 a) (columnAt14 b)) := by
  decide +kernel

theorem complexOrdered14_kernel (z : Unknown 3 11 1 → ℂ)
    (hz : (literalMatrixComplex 3 11 1 4 false).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv14 pick14
    integer_minor_match14 actualComplexMinor14_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match15 :
    concreteMinorInt 1 4 3 11 96 false selectedRows15 =
      (fun a b => literalMatrixInt 1 4 3 11 false (pick15 a) (columnAt15 b)) := by
  decide +kernel

theorem complexOrdered15_kernel (z : Unknown 1 4 3 → ℂ)
    (hz : (literalMatrixComplex 1 4 3 11 false).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv15 pick15
    integer_minor_match15 actualComplexMinor15_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match16 :
    concreteMinorInt 1 4 1 4 32 false selectedRows16 =
      (fun a b => literalMatrixInt 1 4 1 4 false (pick16 a) (columnAt16 b)) := by
  decide +kernel

theorem complexOrdered16_kernel (z : Unknown 1 4 1 → ℂ)
    (hz : (literalMatrixComplex 1 4 1 4 false).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv16 pick16
    integer_minor_match16 actualComplexMinor16_kernel z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integer_minor_match17 :
    concreteMinorInt 1 4 1 4 32 true selectedRows17 =
      (fun a b => literalMatrixInt 1 4 1 4 true (pick17 a) (columnAt17 b)) := by
  decide +kernel

theorem complexOrdered17_kernel (z : Unknown 1 4 1 → ℂ)
    (hz : (literalMatrixComplex 1 4 1 4 true).mulVec z = 0) : z = 0 :=
  complex_full_kernel_of_minor _ _ _ _ _ _ _ columnEquiv17 pick17
    integer_minor_match17 actualComplexMinor17_kernel z hz

#print axioms complex_full_kernel_of_minor
end RectangularH3.ElevenCore
