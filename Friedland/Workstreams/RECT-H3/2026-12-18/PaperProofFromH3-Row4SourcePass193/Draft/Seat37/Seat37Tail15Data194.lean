import TwoTicketNumeric188

namespace RectangularH3.SmallWide.Split188.Seat37Tail15
open Matrix
def pivot : Digits := #[
  #[1,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1,0,0,0,0,0,0,0,0,0,0],
  #[0,0,1,0,0,0,0,0,0,0,0,0],
  #[0,0,0,1,0,0,0,0,0,0,0,0],
  #[0,0,0,0,1,0,0,0,0,0,0,0],
  #[0,0,0,0,0,1,0,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,0,0,0,0],
  #[0,0,0,0,0,0,0,0,1,0,0,0],
  #[0,0,0,0,0,0,0,0,0,1,0,0],
  #[0,0,0,0,0,0,0,0,0,0,1,0],
  #[0,0,0,0,0,0,0,0,0,0,0,1]
]

def free : Digits := #[
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0]
]

def upper : Digits := #[
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0],
  #[0,0]
]

def inverse : Digits := #[
  #[1,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1,0,0,0,0,0,0,0,0,0,0],
  #[0,0,1,0,0,0,0,0,0,0,0,0],
  #[0,0,0,1,0,0,0,0,0,0,0,0],
  #[0,0,0,0,1,0,0,0,0,0,0,0],
  #[0,0,0,0,0,1,0,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,0,0,0,0],
  #[0,0,0,0,0,0,0,0,1,0,0,0],
  #[0,0,0,0,0,0,0,0,0,1,0,0],
  #[0,0,0,0,0,0,0,0,0,0,1,0],
  #[0,0,0,0,0,0,0,0,0,0,0,1]
]

private theorem inverseOK : ∀ x y : Fin 12,
    checkMul 12 pivot inverse x.val y.val = if x = y then 1 else 0 := by decide +kernel
private theorem normalOK : ∀ x : Fin 12, ∀ y : Fin 2,
    (checkMul 12 pivot upper x.val y.val + digit free x.val y.val) % 65521 = 0 := by decide +kernel

theorem rightInverse : (matrixOf pivot : Matrix (Fin 12) (Fin 12) Q) * matrixOf inverse = 1 :=
  check_inverse_sound _ _ inverseOK

theorem normal : (matrixOf pivot : Matrix (Fin 12) (Fin 12) Q) * matrixOf upper =
    -(matrixOf free : Matrix (Fin 12) (Fin 2) Q) :=
  check_normal_sound _ _ _ normalOK
#print axioms rightInverse
#print axioms normal
end RectangularH3.SmallWide.Split188.Seat37Tail15
