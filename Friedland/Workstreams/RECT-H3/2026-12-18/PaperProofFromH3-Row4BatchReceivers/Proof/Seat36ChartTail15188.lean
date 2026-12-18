import TwoTicketNumeric188

namespace RectangularH3.SmallWide.Split188.Tail15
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


set_option maxHeartbeats 4000000 in
private theorem checkPivot : ∀ i j : Fin 13,
    checkMul 13 pivot inverse i.val j.val = if i = j then 1 else 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem checkNormal : ∀ i : Fin 13, ∀ j : Fin 1,
    (checkMul 13 pivot upper i.val j.val + digit free i.val j.val) % 65521 = 0 := by
  decide +kernel

theorem pivot_has_right_inverse :
    (matrixOf pivot : Matrix (Fin 13) (Fin 13) Q) * matrixOf inverse = 1 :=
  check_inverse_sound pivot inverse checkPivot

theorem normal_equation :
    (matrixOf pivot : Matrix (Fin 13) (Fin 13) Q) * matrixOf upper = -(matrixOf free : Matrix (Fin 13) (Fin 1) Q) :=
  check_normal_sound pivot upper free checkNormal

#print axioms pivot_has_right_inverse
#print axioms normal_equation
end RectangularH3.SmallWide.Split188.Tail15
