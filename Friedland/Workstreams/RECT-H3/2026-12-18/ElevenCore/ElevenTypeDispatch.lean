import ElevenJointWitness

namespace RectangularH3.ElevenCore

/-- Select the certified determinant polynomial for an ordered pair.
Unsupported pairs are assigned zero and excluded by the coverage theorem. -/
noncomputable def orderedCondition {I : Type*} [DecidableEq I]
    (s t : I) (a b : Fin 5) : MvPolynomial (ProductVariable I) ℂ :=
  match a.val, b.val, decide (s = t) with
  | 0, 0, false => (orderedPolynomialMinor s t 1 3 1 3 40 pick0 columnAt0).det
  | 0, 0, true => (orderedPolynomialMinor s t 1 3 1 3 40 pick1 columnAt1).det
  | 0, 1, false => (orderedPolynomialMinor s t 1 3 3 10 120 pick2 columnAt2).det
  | 1, 0, false => (orderedPolynomialMinor s t 3 10 1 3 112 pick3 columnAt3).det
  | 1, 1, false => (orderedPolynomialMinor s t 3 10 3 10 336 pick4 columnAt4).det
  | 1, 1, true => (orderedPolynomialMinor s t 3 10 3 10 336 pick5 columnAt5).det
  | 1, 2, false => (orderedPolynomialMinor s t 3 10 2 7 224 pick6 columnAt6).det
  | 2, 1, false => (orderedPolynomialMinor s t 2 7 3 10 216 pick7 columnAt7).det
  | 2, 2, false => (orderedPolynomialMinor s t 2 7 2 7 144 pick8 columnAt8).det
  | 2, 2, true => (orderedPolynomialMinor s t 2 7 2 7 144 pick9 columnAt9).det
  | 2, 3, false => (orderedPolynomialMinor s t 2 7 3 11 216 pick10 columnAt10).det
  | 3, 2, false => (orderedPolynomialMinor s t 3 11 2 7 208 pick11 columnAt11).det
  | 3, 3, false => (orderedPolynomialMinor s t 3 11 3 11 312 pick12 columnAt12).det
  | 3, 3, true => (orderedPolynomialMinor s t 3 11 3 11 312 pick13 columnAt13).det
  | 3, 4, false => (orderedPolynomialMinor s t 3 11 1 4 104 pick14 columnAt14).det
  | 4, 3, false => (orderedPolynomialMinor s t 1 4 3 11 96 pick15 columnAt15).det
  | 4, 4, false => (orderedPolynomialMinor s t 1 4 1 4 32 pick16 columnAt16).det
  | 4, 4, true => (orderedPolynomialMinor s t 1 4 1 4 32 pick17 columnAt17).det
  | _, _, _ => 0

theorem orderedCondition_nonzero {I : Type*} [DecidableEq I]
    (s t : I) (a b : Fin 5)
    (hab : a.val ≤ b.val+1 ∧ b.val ≤ a.val+1)
    (hd : s = t → a = b) :
    orderedCondition s t a b ≠ 0 := by
  fin_cases a <;> fin_cases b <;> by_cases he : s = t <;>
    simp_all [orderedCondition] <;>
    first
    | exact orderedPolynomial0_nonzero s t he
    | exact orderedPolynomial1_nonzero s t he
    | exact orderedPolynomial2_nonzero s t he
    | exact orderedPolynomial3_nonzero s t he
    | exact orderedPolynomial4_nonzero s t he
    | exact orderedPolynomial5_nonzero s t he
    | exact orderedPolynomial6_nonzero s t he
    | exact orderedPolynomial7_nonzero s t he
    | exact orderedPolynomial8_nonzero s t he
    | exact orderedPolynomial9_nonzero s t he
    | exact orderedPolynomial10_nonzero s t he
    | exact orderedPolynomial11_nonzero s t he
    | exact orderedPolynomial12_nonzero s t he
    | exact orderedPolynomial13_nonzero s t he
    | exact orderedPolynomial14_nonzero s t he
    | exact orderedPolynomial15_nonzero s t he
    | exact orderedPolynomial16_nonzero s t he
    | exact orderedPolynomial17_nonzero s t he

noncomputable def radialCondition {I : Type*} (s : I)
    (a : Fin 5) (i : Fin 6) : MvPolynomial (ProductVariable I) ℂ :=
  match a.val, i.val with
  | 0, 0 => (radialPolynomialMinor s 1 3 (0 : Fin 8) radialCert0).det
  | 0, 1 => (radialPolynomialMinor s 1 3 (1 : Fin 8) radialCert1).det
  | 0, 2 => (radialPolynomialMinor s 1 3 (2 : Fin 8) radialCert2).det
  | 0, 3 => (radialPolynomialMinor s 1 3 (3 : Fin 8) radialCert3).det
  | 0, 4 => (radialPolynomialMinor s 1 3 (4 : Fin 8) radialCert4).det
  | 0, 5 => (radialPolynomialMinor s 1 3 (5 : Fin 8) radialCert5).det
  | 1, 0 => (radialPolynomialMinor s 3 10 (0 : Fin 8) radialCert12).det
  | 1, 1 => (radialPolynomialMinor s 3 10 (1 : Fin 8) radialCert13).det
  | 1, 2 => (radialPolynomialMinor s 3 10 (2 : Fin 8) radialCert14).det
  | 1, 3 => (radialPolynomialMinor s 3 10 (3 : Fin 8) radialCert15).det
  | 1, 4 => (radialPolynomialMinor s 3 10 (4 : Fin 8) radialCert16).det
  | 1, 5 => (radialPolynomialMinor s 3 10 (5 : Fin 8) radialCert17).det
  | 2, 0 => (radialPolynomialMinor s 2 7 (0 : Fin 8) radialCert24).det
  | 2, 1 => (radialPolynomialMinor s 2 7 (1 : Fin 8) radialCert25).det
  | 2, 2 => (radialPolynomialMinor s 2 7 (2 : Fin 8) radialCert26).det
  | 2, 3 => (radialPolynomialMinor s 2 7 (3 : Fin 8) radialCert27).det
  | 2, 4 => (radialPolynomialMinor s 2 7 (4 : Fin 8) radialCert28).det
  | 2, 5 => (radialPolynomialMinor s 2 7 (5 : Fin 8) radialCert29).det
  | 3, 0 => (radialPolynomialMinor s 3 11 (0 : Fin 8) radialCert36).det
  | 3, 1 => (radialPolynomialMinor s 3 11 (1 : Fin 8) radialCert37).det
  | 3, 2 => (radialPolynomialMinor s 3 11 (2 : Fin 8) radialCert38).det
  | 3, 3 => (radialPolynomialMinor s 3 11 (3 : Fin 8) radialCert39).det
  | 3, 4 => (radialPolynomialMinor s 3 11 (4 : Fin 8) radialCert40).det
  | 3, 5 => (radialPolynomialMinor s 3 11 (5 : Fin 8) radialCert41).det
  | 4, 0 => (radialPolynomialMinor s 1 4 (0 : Fin 8) radialCert48).det
  | 4, 1 => (radialPolynomialMinor s 1 4 (1 : Fin 8) radialCert49).det
  | 4, 2 => (radialPolynomialMinor s 1 4 (2 : Fin 8) radialCert50).det
  | 4, 3 => (radialPolynomialMinor s 1 4 (3 : Fin 8) radialCert51).det
  | 4, 4 => (radialPolynomialMinor s 1 4 (4 : Fin 8) radialCert52).det
  | 4, 5 => (radialPolynomialMinor s 1 4 (5 : Fin 8) radialCert53).det
  | _, _ => 0

theorem radialCondition_nonzero {I : Type*} (s : I)
    (a : Fin 5) (i : Fin 6) : radialCondition s a i ≠ 0 := by
  fin_cases a <;> fin_cases i <;> simp only [radialCondition] <;>
    first
    | exact radialPolynomial0_nonzero s
    | exact radialPolynomial1_nonzero s
    | exact radialPolynomial2_nonzero s
    | exact radialPolynomial3_nonzero s
    | exact radialPolynomial4_nonzero s
    | exact radialPolynomial5_nonzero s
    | exact radialPolynomial12_nonzero s
    | exact radialPolynomial13_nonzero s
    | exact radialPolynomial14_nonzero s
    | exact radialPolynomial15_nonzero s
    | exact radialPolynomial16_nonzero s
    | exact radialPolynomial17_nonzero s
    | exact radialPolynomial24_nonzero s
    | exact radialPolynomial25_nonzero s
    | exact radialPolynomial26_nonzero s
    | exact radialPolynomial27_nonzero s
    | exact radialPolynomial28_nonzero s
    | exact radialPolynomial29_nonzero s
    | exact radialPolynomial36_nonzero s
    | exact radialPolynomial37_nonzero s
    | exact radialPolynomial38_nonzero s
    | exact radialPolynomial39_nonzero s
    | exact radialPolynomial40_nonzero s
    | exact radialPolynomial41_nonzero s
    | exact radialPolynomial48_nonzero s
    | exact radialPolynomial49_nonzero s
    | exact radialPolynomial50_nonzero s
    | exact radialPolynomial51_nonzero s
    | exact radialPolynomial52_nonzero s
    | exact radialPolynomial53_nonzero s

theorem adjacent_assembly_witness {I : Type*} [Fintype I] [DecidableEq I]
    (typ : I → Fin 5) (q : ℕ)
    (ht : ∀ i, (typ i).val = q ∨ (typ i).val = q+1) :
    ∃ x : ProductVariable I → ℂ,
      (∀ s t, MvPolynomial.eval x (orderedCondition s t (typ s) (typ t)) ≠ 0) ∧
      (∀ s i, MvPolynomial.eval x (radialCondition s (typ s) i) ≠ 0) := by
  apply joint_block_witness
  · intro s t
    exact orderedCondition_nonzero s t _ _
      (adjacent_pair_coverage (fun i => (typ i).val) q ht s t)
      (fun h => congrArg typ h)
  · intro s i
    exact radialCondition_nonzero s (typ s) i

#print axioms adjacent_assembly_witness

end RectangularH3.ElevenCore
