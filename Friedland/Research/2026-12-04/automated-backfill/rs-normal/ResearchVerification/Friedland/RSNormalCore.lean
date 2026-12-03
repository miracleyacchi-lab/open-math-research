import Mathlib

namespace ResearchVerification

/-- Disjoint shifted monomial intervals. Auxiliary, not the original conjecture. -/
theorem rsSeparatedMonomials (d i j x y : ℤ)
    (hd : 0 < d) (hij : i < j) (hx : 0 ≤ x ∧ x < d) (hy : 0 ≤ y ∧ y < d) :
    2 + i*d + x < 2 + j*d + y := by
  have hh : i + 1 ≤ j := by omega
  have hm := mul_le_mul_of_nonneg_right hh (le_of_lt hd)
  nlinarith only [hm, hx.2, hy.1]

/-- The explicit central four-label coefficient matrix, reduced mod 1009. -/
def rsCore4Matrix : Matrix (Fin 8) (Fin 8) (ZMod 1009) :=
  !![994, 612, 540, 391, 682, 746, 1, 0;
  0, 994, 612, 540, 391, 682, 746, 1;
  793, 564, 504, 927, 735, 686, 1, 0;
  0, 793, 564, 504, 927, 735, 686, 1;
  783, 144, 255, 440, 54, 590, 1, 0;
  0, 783, 144, 255, 440, 54, 590, 1;
  909, 665, 114, 452, 901, 532, 1, 0;
  0, 909, 665, 114, 452, 901, 532, 1]

def rsCore4Inverse : Matrix (Fin 8) (Fin 8) (ZMod 1009) :=
  !![855, 459, 343, 919, 253, 200, 456, 440;
  180, 769, 83, 903, 69, 131, 223, 215;
  430, 978, 986, 799, 390, 594, 698, 656;
  674, 653, 617, 453, 252, 810, 277, 102;
  281, 281, 969, 14, 520, 158, 433, 556;
  531, 685, 777, 670, 178, 224, 110, 439;
  703, 559, 540, 985, 459, 327, 627, 147;
  592, 578, 43, 822, 433, 772, 999, 856]

/-- Exact right-inverse certificate; no native computation axiom is invoked. -/
theorem rsCore4RightInverse : rsCore4Matrix * rsCore4Inverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

end ResearchVerification

#print axioms ResearchVerification.rsSeparatedMonomials
#print axioms ResearchVerification.rsCore4RightInverse
