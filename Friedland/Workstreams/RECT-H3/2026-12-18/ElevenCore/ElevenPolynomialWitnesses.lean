import ElevenParametricOrderedMinor

namespace RectangularH3.ElevenCore

theorem orderedPolynomial0_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s ≠ t) :
    (orderedPolynomialMinor s t 1 3 1 3 40 pick0 columnAt0).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 1 1)
  have hd : s = t → (1 : ℕ) = 1 := by
    intro he
    rfl
  rw [orderedPolynomialMinor_replay s t 1 3 1 3 40 hd]
  have hc := actualComplexMinor0_det
  rw [integer_minor_match0] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial1_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s = t) :
    (orderedPolynomialMinor s t 1 3 1 3 40 pick1 columnAt1).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 1 1)
  have hd : s = t → (1 : ℕ) = 1 := by
    intro he
    rfl
  rw [orderedPolynomialMinor_replay s t 1 3 1 3 40 hd]
  have hc := actualComplexMinor1_det
  rw [integer_minor_match1] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial2_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s ≠ t) :
    (orderedPolynomialMinor s t 1 3 3 10 120 pick2 columnAt2).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 1 3)
  have hd : s = t → (1 : ℕ) = 3 := by
    intro he
    exact (hst he).elim
  rw [orderedPolynomialMinor_replay s t 1 3 3 10 120 hd]
  have hc := actualComplexMinor2_det
  rw [integer_minor_match2] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial3_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s ≠ t) :
    (orderedPolynomialMinor s t 3 10 1 3 112 pick3 columnAt3).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 3 1)
  have hd : s = t → (3 : ℕ) = 1 := by
    intro he
    exact (hst he).elim
  rw [orderedPolynomialMinor_replay s t 3 10 1 3 112 hd]
  have hc := actualComplexMinor3_det
  rw [integer_minor_match3] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial4_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s ≠ t) :
    (orderedPolynomialMinor s t 3 10 3 10 336 pick4 columnAt4).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 3 3)
  have hd : s = t → (3 : ℕ) = 3 := by
    intro he
    rfl
  rw [orderedPolynomialMinor_replay s t 3 10 3 10 336 hd]
  have hc := actualComplexMinor4_det
  rw [integer_minor_match4] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial5_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s = t) :
    (orderedPolynomialMinor s t 3 10 3 10 336 pick5 columnAt5).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 3 3)
  have hd : s = t → (3 : ℕ) = 3 := by
    intro he
    rfl
  rw [orderedPolynomialMinor_replay s t 3 10 3 10 336 hd]
  have hc := actualComplexMinor5_det
  rw [integer_minor_match5] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial6_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s ≠ t) :
    (orderedPolynomialMinor s t 3 10 2 7 224 pick6 columnAt6).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 3 2)
  have hd : s = t → (3 : ℕ) = 2 := by
    intro he
    exact (hst he).elim
  rw [orderedPolynomialMinor_replay s t 3 10 2 7 224 hd]
  have hc := actualComplexMinor6_det
  rw [integer_minor_match6] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial7_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s ≠ t) :
    (orderedPolynomialMinor s t 2 7 3 10 216 pick7 columnAt7).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 2 3)
  have hd : s = t → (2 : ℕ) = 3 := by
    intro he
    exact (hst he).elim
  rw [orderedPolynomialMinor_replay s t 2 7 3 10 216 hd]
  have hc := actualComplexMinor7_det
  rw [integer_minor_match7] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial8_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s ≠ t) :
    (orderedPolynomialMinor s t 2 7 2 7 144 pick8 columnAt8).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 2 2)
  have hd : s = t → (2 : ℕ) = 2 := by
    intro he
    rfl
  rw [orderedPolynomialMinor_replay s t 2 7 2 7 144 hd]
  have hc := actualComplexMinor8_det
  rw [integer_minor_match8] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial9_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s = t) :
    (orderedPolynomialMinor s t 2 7 2 7 144 pick9 columnAt9).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 2 2)
  have hd : s = t → (2 : ℕ) = 2 := by
    intro he
    rfl
  rw [orderedPolynomialMinor_replay s t 2 7 2 7 144 hd]
  have hc := actualComplexMinor9_det
  rw [integer_minor_match9] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial10_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s ≠ t) :
    (orderedPolynomialMinor s t 2 7 3 11 216 pick10 columnAt10).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 2 3)
  have hd : s = t → (2 : ℕ) = 3 := by
    intro he
    exact (hst he).elim
  rw [orderedPolynomialMinor_replay s t 2 7 3 11 216 hd]
  have hc := actualComplexMinor10_det
  rw [integer_minor_match10] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial11_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s ≠ t) :
    (orderedPolynomialMinor s t 3 11 2 7 208 pick11 columnAt11).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 3 2)
  have hd : s = t → (3 : ℕ) = 2 := by
    intro he
    exact (hst he).elim
  rw [orderedPolynomialMinor_replay s t 3 11 2 7 208 hd]
  have hc := actualComplexMinor11_det
  rw [integer_minor_match11] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial12_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s ≠ t) :
    (orderedPolynomialMinor s t 3 11 3 11 312 pick12 columnAt12).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 3 3)
  have hd : s = t → (3 : ℕ) = 3 := by
    intro he
    rfl
  rw [orderedPolynomialMinor_replay s t 3 11 3 11 312 hd]
  have hc := actualComplexMinor12_det
  rw [integer_minor_match12] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial13_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s = t) :
    (orderedPolynomialMinor s t 3 11 3 11 312 pick13 columnAt13).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 3 3)
  have hd : s = t → (3 : ℕ) = 3 := by
    intro he
    rfl
  rw [orderedPolynomialMinor_replay s t 3 11 3 11 312 hd]
  have hc := actualComplexMinor13_det
  rw [integer_minor_match13] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial14_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s ≠ t) :
    (orderedPolynomialMinor s t 3 11 1 4 104 pick14 columnAt14).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 3 1)
  have hd : s = t → (3 : ℕ) = 1 := by
    intro he
    exact (hst he).elim
  rw [orderedPolynomialMinor_replay s t 3 11 1 4 104 hd]
  have hc := actualComplexMinor14_det
  rw [integer_minor_match14] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial15_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s ≠ t) :
    (orderedPolynomialMinor s t 1 4 3 11 96 pick15 columnAt15).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 1 3)
  have hd : s = t → (1 : ℕ) = 3 := by
    intro he
    exact (hst he).elim
  rw [orderedPolynomialMinor_replay s t 1 4 3 11 96 hd]
  have hc := actualComplexMinor15_det
  rw [integer_minor_match15] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial16_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s ≠ t) :
    (orderedPolynomialMinor s t 1 4 1 4 32 pick16 columnAt16).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 1 1)
  have hd : s = t → (1 : ℕ) = 1 := by
    intro he
    rfl
  rw [orderedPolynomialMinor_replay s t 1 4 1 4 32 hd]
  have hc := actualComplexMinor16_det
  rw [integer_minor_match16] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem orderedPolynomial17_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (hst : s = t) :
    (orderedPolynomialMinor s t 1 4 1 4 32 pick17 columnAt17).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (replayAssignment s 1 1)
  have hd : s = t → (1 : ℕ) = 1 := by
    intro he
    rfl
  rw [orderedPolynomialMinor_replay s t 1 4 1 4 32 hd]
  have hc := actualComplexMinor17_det
  rw [integer_minor_match17] at hc
  simpa [literalMatrixComplex, hst, Matrix.map_apply] using hc

theorem radialPolynomial0_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 1 3 (0 : Fin 8) radialCert0).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 1 1)
  exact radialPolynomialMinor_witness s 1 3 1 _ radialCert0 radialCert0_check

theorem radialPolynomial1_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 1 3 (1 : Fin 8) radialCert1).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 1 1)
  exact radialPolynomialMinor_witness s 1 3 1 _ radialCert1 radialCert1_check

theorem radialPolynomial2_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 1 3 (2 : Fin 8) radialCert2).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 1 1)
  exact radialPolynomialMinor_witness s 1 3 1 _ radialCert2 radialCert2_check

theorem radialPolynomial3_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 1 3 (3 : Fin 8) radialCert3).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 1 1)
  exact radialPolynomialMinor_witness s 1 3 1 _ radialCert3 radialCert3_check

theorem radialPolynomial4_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 1 3 (4 : Fin 8) radialCert4).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 1 1)
  exact radialPolynomialMinor_witness s 1 3 1 _ radialCert4 radialCert4_check

theorem radialPolynomial5_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 1 3 (5 : Fin 8) radialCert5).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 1 1)
  exact radialPolynomialMinor_witness s 1 3 1 _ radialCert5 radialCert5_check

theorem radialPolynomial12_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 3 10 (0 : Fin 8) radialCert12).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 3 1)
  exact radialPolynomialMinor_witness s 3 10 1 _ radialCert12 radialCert12_check

theorem radialPolynomial13_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 3 10 (1 : Fin 8) radialCert13).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 3 1)
  exact radialPolynomialMinor_witness s 3 10 1 _ radialCert13 radialCert13_check

theorem radialPolynomial14_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 3 10 (2 : Fin 8) radialCert14).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 3 1)
  exact radialPolynomialMinor_witness s 3 10 1 _ radialCert14 radialCert14_check

theorem radialPolynomial15_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 3 10 (3 : Fin 8) radialCert15).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 3 1)
  exact radialPolynomialMinor_witness s 3 10 1 _ radialCert15 radialCert15_check

theorem radialPolynomial16_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 3 10 (4 : Fin 8) radialCert16).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 3 1)
  exact radialPolynomialMinor_witness s 3 10 1 _ radialCert16 radialCert16_check

theorem radialPolynomial17_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 3 10 (5 : Fin 8) radialCert17).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 3 1)
  exact radialPolynomialMinor_witness s 3 10 1 _ radialCert17 radialCert17_check

theorem radialPolynomial24_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 2 7 (0 : Fin 8) radialCert24).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 2 1)
  exact radialPolynomialMinor_witness s 2 7 1 _ radialCert24 radialCert24_check

theorem radialPolynomial25_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 2 7 (1 : Fin 8) radialCert25).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 2 1)
  exact radialPolynomialMinor_witness s 2 7 1 _ radialCert25 radialCert25_check

theorem radialPolynomial26_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 2 7 (2 : Fin 8) radialCert26).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 2 1)
  exact radialPolynomialMinor_witness s 2 7 1 _ radialCert26 radialCert26_check

theorem radialPolynomial27_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 2 7 (3 : Fin 8) radialCert27).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 2 1)
  exact radialPolynomialMinor_witness s 2 7 1 _ radialCert27 radialCert27_check

theorem radialPolynomial28_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 2 7 (4 : Fin 8) radialCert28).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 2 1)
  exact radialPolynomialMinor_witness s 2 7 1 _ radialCert28 radialCert28_check

theorem radialPolynomial29_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 2 7 (5 : Fin 8) radialCert29).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 2 1)
  exact radialPolynomialMinor_witness s 2 7 1 _ radialCert29 radialCert29_check

theorem radialPolynomial36_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 3 11 (0 : Fin 8) radialCert36).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 3 1)
  exact radialPolynomialMinor_witness s 3 11 1 _ radialCert36 radialCert36_check

theorem radialPolynomial37_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 3 11 (1 : Fin 8) radialCert37).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 3 1)
  exact radialPolynomialMinor_witness s 3 11 1 _ radialCert37 radialCert37_check

theorem radialPolynomial38_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 3 11 (2 : Fin 8) radialCert38).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 3 1)
  exact radialPolynomialMinor_witness s 3 11 1 _ radialCert38 radialCert38_check

theorem radialPolynomial39_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 3 11 (3 : Fin 8) radialCert39).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 3 1)
  exact radialPolynomialMinor_witness s 3 11 1 _ radialCert39 radialCert39_check

theorem radialPolynomial40_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 3 11 (4 : Fin 8) radialCert40).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 3 1)
  exact radialPolynomialMinor_witness s 3 11 1 _ radialCert40 radialCert40_check

theorem radialPolynomial41_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 3 11 (5 : Fin 8) radialCert41).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 3 1)
  exact radialPolynomialMinor_witness s 3 11 1 _ radialCert41 radialCert41_check

theorem radialPolynomial48_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 1 4 (0 : Fin 8) radialCert48).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 1 1)
  exact radialPolynomialMinor_witness s 1 4 1 _ radialCert48 radialCert48_check

theorem radialPolynomial49_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 1 4 (1 : Fin 8) radialCert49).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 1 1)
  exact radialPolynomialMinor_witness s 1 4 1 _ radialCert49 radialCert49_check

theorem radialPolynomial50_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 1 4 (2 : Fin 8) radialCert50).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 1 1)
  exact radialPolynomialMinor_witness s 1 4 1 _ radialCert50 radialCert50_check

theorem radialPolynomial51_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 1 4 (3 : Fin 8) radialCert51).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 1 1)
  exact radialPolynomialMinor_witness s 1 4 1 _ radialCert51 radialCert51_check

theorem radialPolynomial52_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 1 4 (4 : Fin 8) radialCert52).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 1 1)
  exact radialPolynomialMinor_witness s 1 4 1 _ radialCert52 radialCert52_check

theorem radialPolynomial53_nonzero {I : Type*} (s : I) :
    (radialPolynomialMinor s 1 4 (5 : Fin 8) radialCert53).det ≠ 0 := by
  apply determinant_polynomial_nonzero _ (radialAssignment 1 1)
  exact radialPolynomialMinor_witness s 1 4 1 _ radialCert53 radialCert53_check

end RectangularH3.ElevenCore
