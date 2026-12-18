import TwoTicketNumeric188

namespace RectangularH3.SmallWide.Split188.Seat37Tail16
open Matrix
def pivot : Digits := #[
  #[1,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,1,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,1,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,1,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,1,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,1,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,1,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,1,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,1,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,1]
]

def free : Digits := #[
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0]
]

def upper : Digits := #[
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0]
]

def inverse : Digits := #[
  #[1,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,1,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,1,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,1,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,1,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,1,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,1,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,1,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,1,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,1]
]

private theorem inverseOK : ∀ x y : Fin 13,
    checkMul 13 pivot inverse x.val y.val = if x = y then 1 else 0 := by decide +kernel
private theorem normalOK : ∀ x : Fin 13, ∀ y : Fin 1,
    (checkMul 13 pivot upper x.val y.val + digit free x.val y.val) % 65521 = 0 := by decide +kernel

theorem rightInverse : (matrixOf pivot : Matrix (Fin 13) (Fin 13) Q) * matrixOf inverse = 1 :=
  check_inverse_sound _ _ inverseOK

theorem normal : (matrixOf pivot : Matrix (Fin 13) (Fin 13) Q) * matrixOf upper =
    -(matrixOf free : Matrix (Fin 13) (Fin 1) Q) :=
  check_normal_sound _ _ _ normalOK
#print axioms rightInverse
#print axioms normal
end RectangularH3.SmallWide.Split188.Seat37Tail16
