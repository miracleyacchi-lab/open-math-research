import KernelBool

/-! An arithmetic derivation certificate. This is not the unspecialized
geometric realization theorem for the augmented tangent problem. -/
namespace RectangularH3.SplitRoute25
set_option maxHeartbeats 96000000
set_option maxRecDepth 16384

def atBit (x i : Nat) : Int := Int.ofNat ((x >>> i) % 2)

/-- 2×2×3 pure arms. Index rows by 6*i + 3*j + k, columns by
two coordinate velocities on each of three A labels, then three B labels. -/
def coefficient (row col : Nat) : Int :=
  let i := row / 6
  let j := row / 3 % 2
  let k := row % 3
  if col < 6 then
    if col % 2 = i then
      atBit (([1,2,3] : List Nat).getD (col/2) 0) j *
        atBit (([7,2,4] : List Nat).getD (col/2) 0) k
    else 0
  else
    if col % 2 = j then
      atBit (([2,3,1] : List Nat).getD (col/2-3) 0) i *
        atBit (([3,6,1] : List Nat).getD (col/2-3) 0) k
    else 0

def inverseRows : List (List Int) := [[0, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0], [0, 1, -1, 0, 0, 1, 1, -1, 1, 0, 0, -1], [0, -1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0], [0, -1, 1, 0, 0, -1, 0, 0, 0, -1, 1, 0], [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, -1, 0, 1, -1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], [0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]]
def inverse (i j : Nat) : Int := (inverseRows.getD i []).getD j 0
def unitTest : Bool := (List.range 12).all fun i => (List.range 12).all fun j =>
  ((List.range 12).map fun k => coefficient i k * inverse k j).sum == (if i = j then 1 else 0)

theorem inverse_check : unitTest = true := by kernel_bool_refl

/-- Seven indices: three axis dimensions, full owners, and A/B/C-only labels.
Permutations act on axes and on the corresponding extra label counts.
Splitting C duplicates old C-only labels and sends each owner in one cell
to a C-only label in the other. -/
inductive Route : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | owner : Route 1 1 1 1 0 0 0
  | arm : Route 1 1 1 0 0 0 1
  | two : Route 1 1 1 0 0 1 1
  | small : unitTest = true → Route 2 2 3 0 3 3 0
  | ab {a b c r x y z : Nat} : Route a b c r x y z → Route b a c r y x z
  | bc {a b c r x y z : Nat} : Route a b c r x y z → Route a c b r x z y
  | split (a b c d r s x p y q z : Nat) :
      Route a b c r x y (z+s) → Route a b d s p q (z+r) →
      Route a b (c+d) (r+s) (x+p) (y+q) z

private theorem part0 : Route 1 1 1 0 0 0 1 :=
  Route.arm
private theorem part1 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part2 : Route 1 2 2 0 0 0 2 :=
  (Route.bc (Route.split 1 2 1 1 0 0 0 0 1 1 0 (Route.bc part1) (Route.bc part1)))
private theorem part3 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part4 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part2)) part3)
private theorem part5 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part4)))
private theorem part6 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part7 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 0 (Route.bc part0) (Route.ab (Route.bc part0)))
private theorem part8 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part6 part7)
private theorem part9 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part8))))
private theorem part10 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part7) (Route.bc part7))
private theorem part11 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part12 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part11)
private theorem part13 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 0 1 1 0 0 0 0 (Route.bc part7) (Route.bc part12))
private theorem part14 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part10 part13)
private theorem part15 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 0 1 6 3 0 0 0 (Route.bc part9) (Route.bc part14))
private theorem part16 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part5)))))
private theorem part17 : Route 4 4 5 1 0 6 9 :=
  (Route.split 4 4 2 3 0 1 0 0 3 3 9 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part16)))
private theorem part18 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part7)
private theorem part19 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part7 part18)
private theorem part20 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part19))))
private theorem part21 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part7) part10)
private theorem part22 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part18))))
private theorem part23 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part18)) (Route.bc part22))
private theorem part24 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part21) (Route.bc part23))
private theorem part25 : Route 1 5 5 0 15 0 2 :=
  (Route.split 1 5 2 3 0 0 6 9 0 0 2 (Route.bc part20) (Route.bc part24))
private theorem part26 : Route 2 5 5 0 15 0 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 2 2 15 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part25)))))
private theorem part27 : Route 2 2 2 0 0 0 4 :=
  (Route.bc (Route.split 2 2 1 1 0 0 0 0 2 2 0 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2))))
private theorem part28 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part27) part3)
private theorem part29 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part10)) (Route.bc (Route.ab (Route.bc part10))))
private theorem part30 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part10)) part29)
private theorem part31 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part23)) (Route.bc (Route.ab (Route.bc part23))))))
private theorem part32 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part30)) part31)
private theorem part33 : Route 2 5 5 0 15 1 3 :=
  (Route.split 2 5 2 3 0 0 7 8 0 1 3 (Route.bc (Route.ab part28)) (Route.bc part32))
private theorem part34 : Route 4 5 5 0 15 1 7 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 4 3 15 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part33)))))
private theorem part35 : Route 4 5 9 1 21 16 0 :=
  (Route.split 4 5 4 5 1 0 6 15 9 7 0 (Route.bc (Route.ab part17)) (Route.bc part34))
private theorem part36 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part21))))
private theorem part37 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part10)))
private theorem part38 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part37 part29)
private theorem part39 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part36 part38)
private theorem part40 : Route 2 4 7 0 12 1 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 6 6 2 2 1 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part39))))
private theorem part41 : Route 1 1 3 1 0 0 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 0 0 part0 part12)
private theorem part42 : Route 1 2 3 1 2 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 0 0 0 0 (Route.bc (Route.ab part18)) (Route.bc part41)))
private theorem part43 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part42)) (Route.bc part3))
private theorem part44 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part3) (Route.bc part3))
private theorem part45 : Route 2 3 7 1 9 0 2 :=
  (Route.split 2 3 3 4 1 0 3 6 0 0 2 part43 part44)
private theorem part46 : Route 2 5 7 1 15 0 4 :=
  (Route.bc (Route.split 2 7 2 3 0 1 6 9 2 2 0 (Route.bc (Route.ab part39)) (Route.bc part45)))
private theorem part47 : Route 2 7 9 1 27 8 0 :=
  (Route.split 2 7 4 5 0 1 12 15 4 4 0 (Route.bc part40) (Route.bc part46))
private theorem part48 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part21) (Route.bc part21))
private theorem part49 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part19) (Route.bc part19)))
private theorem part50 : Route 1 3 5 0 6 3 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 2 4 0 0 3 (Route.bc part19) (Route.bc part49)))
private theorem part51 : Route 1 3 9 0 12 5 0 :=
  (Route.split 1 3 4 5 0 0 6 6 2 3 0 part48 part50)
private theorem part52 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part7 part7)
private theorem part53 : Route 1 1 9 0 4 5 0 :=
  (Route.split 1 1 4 5 0 0 2 2 2 3 0 part52 part19)
private theorem part54 : Route 1 2 9 0 8 5 0 :=
  (Route.bc (Route.split 1 9 1 1 0 0 4 4 0 0 5 (Route.bc part53) (Route.bc part53)))
private theorem part55 : Route 1 4 9 0 16 5 0 :=
  (Route.bc (Route.split 1 9 2 2 0 0 8 8 0 0 5 (Route.bc part54) (Route.bc part54)))
private theorem part56 : Route 1 7 9 0 28 5 0 :=
  (Route.bc (Route.split 1 9 3 4 0 0 12 16 0 0 5 (Route.bc part51) (Route.bc part55)))
private theorem part57 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part30 part38)
private theorem part58 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 0 1 0 0 1 0 1 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part13)))
private theorem part59 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part37 part58)
private theorem part60 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 0 1 1 0 2 3 1 part30 part59)
private theorem part61 : Route 2 4 7 1 10 1 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 5 5 2 1 1 (Route.bc (Route.ab part57)) (Route.bc (Route.ab part60))))
private theorem part62 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part23)))))
private theorem part63 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part18) (Route.bc part18)))
private theorem part64 : Route 2 2 3 0 2 4 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 2 2 0 0 2 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part63)))))
private theorem part65 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part30) (Route.bc (Route.ab part64)))
private theorem part66 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 3 4 0 0 6 5 0 2 2 part62 part65)
private theorem part67 : Route 2 5 7 1 16 1 3 :=
  (Route.bc (Route.split 2 7 2 3 1 0 5 11 1 2 1 (Route.bc (Route.ab part60)) (Route.bc part66)))
private theorem part68 : Route 2 7 9 2 26 6 0 :=
  (Route.split 2 7 4 5 1 1 10 16 3 3 0 (Route.bc part61) (Route.bc part67))
private theorem part69 : Route 3 7 9 2 26 11 0 :=
  (Route.ab (Route.bc (Route.split 7 9 1 2 0 2 5 6 0 0 26 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part68)))))
private theorem part70 : Route 5 7 9 3 25 19 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 3 1 2 8 11 0 0 25 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part69)))))
private theorem part71 : Route 5 9 11 4 41 0 18 :=
  (Route.split 5 9 4 7 1 3 16 25 0 0 18 (Route.bc (Route.ab part35)) (Route.bc part70))
private theorem part72 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 0 1 3 2 2 part36 part30)
private theorem part73 : Route 2 4 6 0 10 1 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 2 2 1 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part72))))
private theorem part74 : Route 2 3 3 0 0 3 3 :=
  (Route.split 2 3 1 2 0 0 0 0 1 2 3 (Route.bc (Route.ab part21)) (Route.bc part36))
private theorem part75 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part74)))
private theorem part76 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part10)) (Route.ab part58))
private theorem part77 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part64)) (Route.bc part76))
private theorem part78 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part48)) (Route.bc (Route.ab part77))))
private theorem part79 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 3 3 0 1 6 3 0 1 5 (Route.bc part75) (Route.bc part78))
private theorem part80 : Route 4 5 6 1 2 9 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 1 1 4 5 9 (Route.bc (Route.ab part73)) (Route.bc (Route.ab part79))))
private theorem part81 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part42))))
private theorem part82 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part30 part81)
private theorem part83 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 1 1 2 1 4 (Route.bc part72) (Route.bc part82)))
private theorem part84 : Route 2 6 6 1 3 4 5 :=
  (Route.bc (Route.split 2 6 2 4 0 1 1 2 2 3 4 (Route.bc part72) (Route.bc part83)))
private theorem part85 : Route 4 6 6 2 2 8 10 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 4 4 5 5 2 (Route.bc (Route.ab part84)) (Route.bc (Route.ab part84)))))
private theorem part86 : Route 4 6 11 3 4 19 7 :=
  (Route.split 4 6 5 6 1 2 2 2 9 10 7 (Route.bc part80) (Route.bc part85))
private theorem part87 : Route 2 3 5 0 0 5 3 :=
  (Route.split 2 3 2 3 0 0 0 0 2 3 3 (Route.bc part36) part74)
private theorem part88 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part21)) (Route.bc part3))
private theorem part89 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 3 3 0 0 0 3 3 1 3 part74 part88)
private theorem part90 : Route 2 3 11 0 3 9 3 :=
  (Route.split 2 3 5 6 0 0 0 3 5 4 3 part87 part89)
private theorem part91 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part21)) (Route.bc part81))
private theorem part92 : Route 2 3 5 1 0 4 2 :=
  (Route.split 2 3 2 3 0 1 0 0 2 2 2 (Route.bc part36) part91)
private theorem part93 : Route 2 3 11 1 3 8 2 :=
  (Route.split 2 3 5 6 1 0 0 3 4 4 2 part92 part89)
private theorem part94 : Route 2 6 11 1 6 8 5 :=
  (Route.bc (Route.split 2 11 3 3 0 1 3 3 3 2 8 (Route.bc part90) (Route.bc part93)))
private theorem part95 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part3) part88)
private theorem part96 : Route 3 3 4 2 0 4 2 :=
  (Route.split 3 3 2 2 1 1 0 0 2 2 2 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part43)))
private theorem part97 : Route 3 4 5 3 1 3 3 :=
  (Route.split 3 4 2 3 1 2 1 0 1 2 3 (Route.bc (Route.ab part77)) (Route.bc part96))
private theorem part98 : Route 3 5 6 3 2 6 3 :=
  (Route.split 3 5 2 4 0 3 1 1 3 3 3 (Route.bc (Route.ab part95)) (Route.bc part97))
private theorem part99 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part3) part44)
private theorem part100 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part18) (Route.bc part63))
private theorem part101 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part100)) (Route.bc (Route.ab (Route.bc part100))))))
private theorem part102 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part101 part62)
private theorem part103 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part102))))
private theorem part104 : Route 3 6 6 0 2 8 9 :=
  (Route.split 3 6 2 4 0 0 0 2 3 5 9 (Route.bc (Route.ab part99)) (Route.bc part103))
private theorem part105 : Route 3 6 11 3 4 11 6 :=
  (Route.split 3 6 5 6 3 0 2 2 3 8 6 (Route.bc part98) part104)
private theorem part106 : Route 5 6 11 4 3 19 11 :=
  (Route.ab (Route.bc (Route.split 6 11 2 3 1 3 8 11 5 6 3 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part105)))))
private theorem part107 : Route 6 9 11 7 38 0 18 :=
  (Route.bc (Route.split 6 11 4 5 3 4 19 19 7 11 0 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part106))))
private theorem part108 : Route 9 11 11 11 0 34 36 :=
  (Route.bc (Route.split 9 11 5 6 4 7 0 0 18 18 34 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part107))))
private theorem part109 : Route 5 8 9 2 32 20 0 :=
  (Route.bc (Route.split 5 9 4 4 1 1 16 16 0 0 20 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part35))))
private theorem part110 : Route 5 9 12 3 48 0 19 :=
  (Route.split 5 9 4 8 1 2 16 32 0 0 19 (Route.bc (Route.ab part35)) (Route.bc part109))
private theorem part111 : Route 2 3 6 0 0 6 3 :=
  (Route.split 2 3 3 3 0 0 0 0 3 3 3 part74 part74)
private theorem part112 : Route 3 4 6 0 12 0 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 3 3 0 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part111))))
private theorem part113 : Route 1 2 6 0 6 0 1 :=
  (Route.split 1 2 3 3 0 0 3 3 0 0 1 part21 part21)
private theorem part114 : Route 1 4 6 0 12 0 2 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 1 1 0 (Route.bc part113) (Route.bc part113)))
private theorem part115 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part29) (Route.bc part29))
private theorem part116 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part29 part58)
private theorem part117 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part115)) (Route.bc (Route.ab part116))))
private theorem part118 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part4)) part117)
private theorem part119 : Route 3 4 6 1 11 1 4 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 0 1 2 2 11 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part118)))))
private theorem part120 : Route 4 6 6 1 1 10 11 :=
  (Route.split 4 6 3 3 0 1 0 1 6 4 11 (Route.bc (Route.ab part112)) (Route.bc (Route.ab part119)))
private theorem part121 : Route 4 6 6 2 2 9 9 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 4 5 5 4 2 (Route.bc (Route.ab part84)) (Route.bc (Route.ab (Route.bc part84))))))
private theorem part122 : Route 4 6 12 3 3 20 8 :=
  (Route.split 4 6 6 6 1 2 1 2 11 9 8 (Route.bc part120) part121)
private theorem part123 : Route 3 6 6 0 4 7 9 :=
  (Route.split 3 6 2 4 0 0 2 2 2 5 9 (Route.bc (Route.ab part102)) (Route.bc part103))
private theorem part124 : Route 5 6 6 1 3 12 13 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 1 0 5 7 4 9 3 (Route.bc (Route.ab (Route.bc part84))) (Route.bc (Route.ab part123)))))
private theorem part125 : Route 2 2 6 0 0 6 2 :=
  (Route.bc (Route.split 2 6 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part113))))
private theorem part126 : Route 2 5 6 0 15 0 5 :=
  (Route.bc (Route.split 2 6 2 3 0 0 6 9 2 3 0 (Route.bc (Route.ab part125)) (Route.bc part99)))
private theorem part127 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part63)) (Route.bc part76))
private theorem part128 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part62 part127)
private theorem part129 : Route 2 5 6 2 13 0 2 :=
  (Route.bc (Route.split 2 6 2 3 1 1 4 9 1 1 0 (Route.bc (Route.ab part82)) (Route.bc part128)))
private theorem part130 : Route 4 5 6 2 13 0 7 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 2 0 0 5 2 13 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part129)))))
private theorem part131 : Route 5 6 6 2 0 12 13 :=
  (Route.split 5 6 2 4 0 2 0 0 5 7 13 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part130)))
private theorem part132 : Route 5 6 12 3 3 25 11 :=
  (Route.split 5 6 6 6 1 2 3 0 12 13 11 part124 (Route.bc part131))
private theorem part133 : Route 6 9 12 6 45 0 19 :=
  (Route.bc (Route.split 6 12 4 5 3 3 20 25 8 11 0 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part132))))
private theorem part134 : Route 9 11 12 9 0 42 38 :=
  (Route.bc (Route.split 9 12 5 6 3 6 0 0 19 19 42 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part133))))
private theorem part135 : Route 9 11 23 20 0 76 27 :=
  (Route.split 9 11 11 12 11 9 0 0 34 42 27 part108 part134)
private theorem part136 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part10 part21)
private theorem part137 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part136))))
private theorem part138 : Route 2 2 11 0 1 10 2 :=
  (Route.split 2 2 5 6 0 0 0 1 5 5 2 part137 part72)
private theorem part139 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part37 part30)
private theorem part140 : Route 2 2 6 1 0 5 1 :=
  (Route.split 2 2 3 3 0 1 0 0 3 2 1 part36 part81)
private theorem part141 : Route 2 2 11 1 1 9 1 :=
  (Route.split 2 2 5 6 0 1 1 0 4 5 1 part139 part140)
private theorem part142 : Route 2 4 11 1 2 9 3 :=
  (Route.bc (Route.split 2 11 2 2 0 1 1 1 2 1 9 (Route.bc part138) (Route.bc part141)))
private theorem part143 : Route 2 6 11 1 3 9 5 :=
  (Route.bc (Route.split 2 11 2 4 0 1 1 2 2 3 9 (Route.bc part138) (Route.bc part142)))
private theorem part144 : Route 2 4 11 0 2 10 4 :=
  (Route.bc (Route.split 2 11 2 2 0 0 1 1 2 2 10 (Route.bc part138) (Route.bc part138)))
private theorem part145 : Route 2 8 11 1 4 9 7 :=
  (Route.bc (Route.split 2 11 4 4 0 1 2 2 4 3 9 (Route.bc part144) (Route.bc part142)))
private theorem part146 : Route 2 11 14 2 7 12 8 :=
  (Route.split 2 11 6 8 1 1 3 4 5 7 8 (Route.bc part143) (Route.bc part145))
private theorem part147 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part72) (Route.bc part72)))
private theorem part148 : Route 2 6 6 0 3 5 6 :=
  (Route.bc (Route.split 2 6 2 4 0 0 1 2 2 4 5 (Route.bc part72) (Route.bc part147)))
private theorem part149 : Route 2 6 8 1 4 7 4 :=
  (Route.split 2 6 4 4 0 1 2 2 4 3 4 (Route.bc part147) (Route.bc part83))
private theorem part150 : Route 2 6 14 1 7 13 4 :=
  (Route.split 2 6 6 8 0 1 3 4 6 7 4 (Route.bc part148) part149)
private theorem part151 : Route 2 12 14 2 14 12 8 :=
  (Route.bc (Route.split 2 14 6 6 1 1 7 7 4 4 12 (Route.bc part150) (Route.bc part150)))
private theorem part152 : Route 2 14 23 4 21 16 10 :=
  (Route.split 2 14 11 12 2 2 7 14 8 8 10 (Route.bc part146) (Route.bc part151))
private theorem part153 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part10 part10)
private theorem part154 : Route 1 2 7 0 7 0 1 :=
  (Route.split 1 2 3 4 0 0 3 4 0 0 1 part21 part153)
private theorem part155 : Route 2 2 7 0 0 7 2 :=
  (Route.bc (Route.split 2 7 1 1 0 0 0 0 1 1 7 (Route.bc (Route.ab part154)) (Route.bc (Route.ab part154))))
private theorem part156 : Route 2 2 14 0 1 13 2 :=
  (Route.split 2 2 7 7 0 0 0 1 7 6 2 part155 part39)
private theorem part157 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part158 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part157)
private theorem part159 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 0 1 1 0 1 (Route.bc part158) (Route.bc part7))
private theorem part160 : Route 1 2 4 0 3 1 1 :=
  (Route.split 1 2 2 2 0 0 1 2 1 0 1 part159 part10)
private theorem part161 : Route 1 2 7 0 6 1 1 :=
  (Route.split 1 2 3 4 0 0 3 3 0 1 1 part21 part160)
private theorem part162 : Route 2 3 7 0 2 6 3 :=
  (Route.bc (Route.split 2 7 1 2 0 0 1 1 1 2 6 (Route.bc (Route.ab part161)) (Route.bc part39)))
private theorem part163 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part36) (Route.bc part81))
private theorem part164 : Route 2 3 7 1 0 6 2 :=
  (Route.split 2 3 3 4 0 1 0 0 3 3 2 part74 part163)
private theorem part165 : Route 2 3 14 1 2 12 2 :=
  (Route.split 2 3 7 7 0 1 2 0 6 6 2 part162 part164)
private theorem part166 : Route 2 5 14 1 3 12 4 :=
  (Route.bc (Route.split 2 14 2 3 0 1 1 2 2 2 12 (Route.bc part156) (Route.bc part165)))
private theorem part167 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part36) (Route.bc part36))
private theorem part168 : Route 2 3 7 0 0 7 3 :=
  (Route.split 2 3 3 4 0 0 0 0 3 4 3 part74 part167)
private theorem part169 : Route 2 6 7 1 0 6 5 :=
  (Route.bc (Route.split 2 7 3 3 0 1 0 0 3 2 6 (Route.bc part168) (Route.bc part164)))
private theorem part170 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 1 1 2 1 5 (Route.bc part39) (Route.bc part60)))
private theorem part171 : Route 2 6 7 1 3 5 5 :=
  (Route.bc (Route.split 2 7 2 4 0 1 1 2 2 3 5 (Route.bc part39) (Route.bc part170)))
private theorem part172 : Route 2 6 14 2 3 11 4 :=
  (Route.split 2 6 7 7 1 1 0 3 6 5 4 part169 part171)
private theorem part173 : Route 2 11 14 3 6 10 8 :=
  (Route.bc (Route.split 2 14 5 6 1 2 3 3 4 4 10 (Route.bc part166) (Route.bc part172)))
private theorem part174 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part29) (Route.ab (Route.bc part29)))
private theorem part175 : Route 2 2 6 0 4 5 1 :=
  (Route.split 2 2 2 4 0 0 1 3 2 3 1 (Route.bc part29) part174)
private theorem part176 : Route 2 4 6 0 5 5 3 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 4 2 1 5 (Route.bc part72) (Route.bc part175)))
private theorem part177 : Route 2 6 6 0 6 5 5 :=
  (Route.split 2 6 2 4 0 0 1 5 2 3 5 (Route.bc part72) (Route.bc part176))
private theorem part178 : Route 2 6 14 1 10 12 4 :=
  (Route.split 2 6 6 8 0 1 6 4 5 7 4 part177 part149)
private theorem part179 : Route 2 12 14 3 13 10 8 :=
  (Route.bc (Route.split 2 14 6 6 1 2 10 3 4 4 10 (Route.bc part178) (Route.bc part172)))
private theorem part180 : Route 2 14 23 6 19 16 7 :=
  (Route.split 2 14 11 12 3 3 6 13 8 8 7 (Route.bc part173) (Route.bc part179))
private theorem part181 : Route 4 14 23 10 15 32 17 :=
  (Route.ab (Route.bc (Route.split 14 23 2 2 4 6 16 16 10 7 15 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part180)))))
private theorem part182 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part3) part43)
private theorem part183 : Route 2 5 5 1 10 0 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 4 6 2 2 0 (Route.bc (Route.ab part139)) (Route.bc part182)))
private theorem part184 : Route 2 5 11 1 25 0 4 :=
  (Route.split 2 5 5 6 1 0 10 15 0 0 4 part183 part126)
private theorem part185 : Route 4 5 11 2 24 0 8 :=
  (Route.ab (Route.bc (Route.split 5 11 2 2 1 1 0 0 4 4 24 (Route.bc (Route.ab part184)) (Route.bc (Route.ab part184)))))
private theorem part186 : Route 5 6 11 3 0 23 12 :=
  (Route.bc (Route.split 5 11 2 4 1 2 0 0 4 8 23 (Route.bc (Route.ab part184)) (Route.bc (Route.ab part185))))
private theorem part187 : Route 2 2 4 0 0 4 2 :=
  (Route.bc (Route.split 2 4 1 1 0 0 0 0 1 1 4 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part153))))
private theorem part188 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part187 part38)
private theorem part189 : Route 2 4 8 0 2 7 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 1 1 2 2 7 (Route.bc part188) (Route.bc part188)))
private theorem part190 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part44)))
private theorem part191 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part77)))
private theorem part192 : Route 3 4 8 1 1 10 5 :=
  (Route.split 3 4 4 4 0 1 0 1 6 4 5 part190 part191)
private theorem part193 : Route 4 5 8 1 17 1 9 :=
  (Route.bc (Route.split 4 8 2 3 0 1 7 10 4 5 1 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part192))))
private theorem part194 : Route 2 5 7 0 16 2 4 :=
  (Route.bc (Route.split 2 7 2 3 0 0 5 11 2 2 2 (Route.bc (Route.ab part57)) (Route.bc part66)))
private theorem part195 : Route 4 5 7 1 15 2 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 0 1 2 0 4 4 15 (Route.bc (Route.ab part194)) (Route.bc (Route.ab part46)))))
private theorem part196 : Route 5 7 8 2 4 16 14 :=
  (Route.split 5 7 4 4 1 1 2 2 8 8 14 (Route.bc (Route.ab part195)) (Route.bc (Route.ab part195)))
private theorem part197 : Route 5 8 11 3 5 23 15 :=
  (Route.split 5 8 4 7 1 2 1 4 9 14 15 (Route.bc (Route.ab part193)) (Route.bc part196))
private theorem part198 : Route 5 11 14 6 5 27 20 :=
  (Route.split 5 11 6 8 3 3 0 5 12 15 20 (Route.bc part186) (Route.bc part197))
private theorem part199 : Route 2 2 8 1 1 6 1 :=
  (Route.split 2 2 4 4 0 1 1 0 3 3 1 part38 part59)
private theorem part200 : Route 2 4 8 1 2 6 3 :=
  (Route.bc (Route.split 2 8 2 2 0 1 1 1 2 1 6 (Route.bc part188) (Route.bc part199)))
private theorem part201 : Route 2 6 8 1 3 6 5 :=
  (Route.bc (Route.split 2 8 2 4 0 1 1 2 2 3 6 (Route.bc part188) (Route.bc part200)))
private theorem part202 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part44)) part191)
private theorem part203 : Route 3 6 8 2 2 10 6 :=
  (Route.split 3 6 4 4 1 1 1 1 5 5 6 (Route.bc part202) (Route.bc part202))
private theorem part204 : Route 5 6 8 3 1 16 11 :=
  (Route.ab (Route.bc (Route.split 6 8 2 3 1 2 6 10 5 6 1 (Route.bc (Route.ab part201)) (Route.bc (Route.ab part203)))))
private theorem part205 : Route 5 8 12 6 2 22 13 :=
  (Route.split 5 8 6 6 3 3 1 1 11 11 13 (Route.bc part204) (Route.bc part204))
private theorem part206 : Route 5 12 14 9 5 24 19 :=
  (Route.split 5 12 6 8 3 6 3 2 11 13 19 (Route.bc part132) (Route.bc part205))
private theorem part207 : Route 5 14 23 15 10 39 18 :=
  (Route.split 5 14 11 12 6 9 5 5 20 19 18 (Route.bc part198) (Route.bc part206))
private theorem part208 : Route 9 14 23 25 0 71 35 :=
  (Route.ab (Route.bc (Route.split 14 23 4 5 10 15 32 39 17 18 0 (Route.bc (Route.ab part181)) (Route.bc (Route.ab part207)))))
private theorem part209 : Route 9 23 25 45 0 62 51 :=
  (Route.split 9 23 11 14 20 25 0 0 27 35 51 (Route.bc part135) (Route.bc part208))
private theorem part210 : Route 2 4 11 0 20 1 4 :=
  (Route.bc (Route.split 2 11 2 2 0 0 10 10 2 2 1 (Route.bc (Route.ab part138)) (Route.bc (Route.ab part138))))
private theorem part211 : Route 2 9 11 1 45 0 8 :=
  (Route.bc (Route.split 2 11 4 5 0 1 20 25 4 4 0 (Route.bc part210) (Route.bc part184)))
private theorem part212 : Route 4 9 11 2 44 0 16 :=
  (Route.ab (Route.bc (Route.split 9 11 2 2 1 1 0 0 8 8 44 (Route.bc (Route.ab part211)) (Route.bc (Route.ab part211)))))
private theorem part213 : Route 6 9 11 3 43 0 24 :=
  (Route.ab (Route.bc (Route.split 9 11 2 4 1 2 0 0 8 16 43 (Route.bc (Route.ab part211)) (Route.bc (Route.ab part212)))))
private theorem part214 : Route 5 7 9 4 24 17 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 3 2 2 6 11 0 0 24 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part69)))))
private theorem part215 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part88))))
private theorem part216 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part63) (Route.bc part63))
private theorem part217 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part3) (Route.bc part81))
private theorem part218 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part216)) (Route.bc (Route.ab part217))))
private theorem part219 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part215 part218)
private theorem part220 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part88) (Route.bc part43))
private theorem part221 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part31)))
private theorem part222 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 2 5 6 3 1 (Route.bc (Route.ab part221)) (Route.bc (Route.ab (Route.bc part215))))
private theorem part223 : Route 3 5 6 1 14 6 1 :=
  (Route.bc (Route.split 3 6 2 3 1 0 5 9 0 1 6 (Route.bc (Route.ab part220)) (Route.bc (Route.ab part222))))
private theorem part224 : Route 3 6 7 2 19 1 5 :=
  (Route.split 3 6 2 5 1 1 5 14 0 1 5 (Route.bc (Route.ab part220)) (Route.bc part223))
private theorem part225 : Route 3 7 9 3 25 9 0 :=
  (Route.split 3 7 3 6 1 2 6 19 4 5 0 (Route.bc (Route.ab part219)) (Route.bc part224))
private theorem part226 : Route 6 7 9 5 23 20 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 2 3 11 9 0 0 23 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part225)))))
private theorem part227 : Route 7 9 11 9 37 0 19 :=
  (Route.split 7 9 5 6 4 5 17 20 0 0 19 (Route.bc (Route.ab part214)) (Route.bc (Route.ab part226)))
private theorem part228 : Route 9 11 13 12 0 43 34 :=
  (Route.split 9 11 6 7 3 9 0 0 24 19 34 (Route.bc (Route.ab part213)) (Route.bc (Route.ab part227)))
private theorem part229 : Route 9 11 26 24 0 86 22 :=
  (Route.split 9 11 13 13 12 12 0 0 43 43 22 part228 part228)
private theorem part230 : Route 9 12 12 12 0 38 39 :=
  (Route.split 9 12 6 6 6 6 0 0 19 19 39 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part133)))
private theorem part231 : Route 2 2 14 0 2 12 2 :=
  (Route.split 2 2 7 7 0 0 1 1 6 6 2 part39 part39)
private theorem part232 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part36) (Route.bc part3))
private theorem part233 : Route 2 3 7 0 3 5 3 :=
  (Route.split 2 3 3 4 0 0 0 3 3 2 3 part74 part232)
private theorem part234 : Route 2 3 14 1 3 11 2 :=
  (Route.split 2 3 7 7 0 1 3 0 5 6 2 part233 part164)
private theorem part235 : Route 2 5 14 1 5 11 4 :=
  (Route.bc (Route.split 2 14 2 3 0 1 2 3 2 2 11 (Route.bc part231) (Route.bc part234)))
private theorem part236 : Route 4 5 14 2 4 22 8 :=
  (Route.ab (Route.bc (Route.split 5 14 2 2 1 1 11 11 4 4 4 (Route.bc (Route.ab part235)) (Route.bc (Route.ab part235)))))
private theorem part237 : Route 4 5 5 2 9 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 0 0 4 4 9 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part183)))))
private theorem part238 : Route 5 5 6 3 0 12 8 :=
  (Route.split 5 5 2 4 1 2 0 0 4 8 8 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part237)))
private theorem part239 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part37)) part3)
private theorem part240 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc part239) (Route.bc part239)))
private theorem part241 : Route 2 5 8 0 20 0 5 :=
  (Route.split 2 5 4 4 0 0 10 10 0 0 5 (Route.bc part240) (Route.bc part240))
private theorem part242 : Route 2 3 4 0 2 3 3 :=
  (Route.bc (Route.split 2 4 1 2 0 0 1 1 1 2 3 (Route.bc (Route.ab part160)) (Route.bc part38)))
private theorem part243 : Route 2 3 8 1 2 6 2 :=
  (Route.split 2 3 4 4 0 1 2 0 3 3 2 part242 part163)
private theorem part244 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part100)))))
private theorem part245 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part244)) (Route.bc (Route.ab part88)))
private theorem part246 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part88)))
private theorem part247 : Route 3 3 8 0 3 13 3 :=
  (Route.split 3 3 4 4 0 0 1 2 7 6 3 part245 part246)
private theorem part248 : Route 3 5 8 1 19 2 5 :=
  (Route.bc (Route.split 3 8 2 3 1 0 6 13 2 3 2 (Route.bc (Route.ab part243)) (Route.bc (Route.ab part247))))
private theorem part249 : Route 5 5 8 1 2 19 10 :=
  (Route.bc (Route.split 5 8 2 3 0 1 0 2 5 5 19 (Route.bc (Route.ab part241)) (Route.bc (Route.ab part248))))
private theorem part250 : Route 5 5 14 4 2 31 7 :=
  (Route.split 5 5 6 8 3 1 0 2 12 19 7 part238 part249)
private theorem part251 : Route 5 9 14 6 53 0 15 :=
  (Route.bc (Route.split 5 14 4 5 2 4 22 31 8 7 0 (Route.bc (Route.ab part236)) (Route.bc (Route.ab part250))))
private theorem part252 : Route 3 4 7 0 10 3 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 5 5 3 3 3 (Route.bc (Route.ab part233)) (Route.bc (Route.ab part233))))
private theorem part253 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part4) (Route.bc part4))
private theorem part254 : Route 4 4 4 0 0 6 10 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 0 5 5 6 (Route.bc (Route.ab part253)) (Route.bc (Route.ab part253))))
private theorem part255 : Route 4 4 7 1 0 9 9 :=
  (Route.split 4 4 3 4 1 0 0 0 3 6 9 (Route.bc (Route.ab part16)) part254)
private theorem part256 : Route 4 7 7 1 3 9 15 :=
  (Route.bc (Route.split 4 7 3 4 0 1 3 0 6 9 9 (Route.bc (Route.ab part252)) (Route.bc part255)))
private theorem part257 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part30)) (Route.bc part43))
private theorem part258 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part257)))))
private theorem part259 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part50)))))
private theorem part260 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 0 1 6 4 0 0 5 (Route.bc (Route.ab part259)) (Route.bc (Route.ab part257))))
private theorem part261 : Route 3 5 7 2 17 0 4 :=
  (Route.split 3 5 3 4 1 1 7 10 0 0 4 (Route.bc (Route.ab part258)) (Route.bc part260))
private theorem part262 : Route 2 4 7 0 2 6 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 1 1 2 2 6 (Route.bc part39) (Route.bc part39)))
private theorem part263 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part62)))
private theorem part264 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part216)) (Route.bc (Route.ab part216)))))
private theorem part265 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 0 1 0 1 4 2 3 (Route.bc (Route.ab part264)) (Route.bc (Route.ab part217))))
private theorem part266 : Route 3 4 7 1 1 12 3 :=
  (Route.split 3 4 3 4 0 1 0 1 6 6 3 (Route.bc part263) (Route.bc part265))
private theorem part267 : Route 4 5 7 1 18 1 7 :=
  (Route.bc (Route.split 4 7 2 3 0 1 6 12 4 3 1 (Route.bc (Route.ab part262)) (Route.bc (Route.ab part266))))
private theorem part268 : Route 5 7 7 3 1 11 16 :=
  (Route.split 5 7 3 4 2 1 0 1 4 7 16 (Route.bc (Route.ab part261)) (Route.bc (Route.ab part267)))
private theorem part269 : Route 7 7 9 4 25 26 0 :=
  (Route.split 7 7 4 5 1 3 9 16 15 11 0 (Route.bc (Route.ab part256)) (Route.bc (Route.ab (Route.bc part268))))
private theorem part270 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part6)
private theorem part271 : Route 1 1 7 0 1 6 0 :=
  (Route.split 1 1 3 4 0 0 0 1 3 3 0 part270 part8)
private theorem part272 : Route 1 2 7 0 2 6 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 1 1 0 0 6 (Route.bc part271) (Route.bc part271)))
private theorem part273 : Route 1 3 7 0 3 6 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 1 2 0 0 6 (Route.bc part271) (Route.bc part272)))
private theorem part274 : Route 3 4 7 1 12 2 4 :=
  (Route.bc (Route.split 3 7 1 3 0 1 6 6 0 4 2 (Route.bc (Route.ab part273)) (Route.bc (Route.ab part219))))
private theorem part275 : Route 2 2 7 1 0 6 1 :=
  (Route.split 2 2 3 4 0 1 0 0 3 3 1 part36 part59)
private theorem part276 : Route 2 4 7 1 12 0 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 6 6 2 1 0 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part275))))
private theorem part277 : Route 4 4 7 2 0 11 6 :=
  (Route.bc (Route.split 4 7 2 2 1 1 0 0 3 3 11 (Route.bc (Route.ab part276)) (Route.bc (Route.ab part276))))
private theorem part278 : Route 4 7 7 3 2 10 10 :=
  (Route.split 4 7 3 4 1 2 2 0 4 6 10 (Route.bc (Route.ab part274)) (Route.bc part277))
private theorem part279 : Route 3 3 7 0 3 11 3 :=
  (Route.split 3 3 3 4 0 0 1 2 5 6 3 (Route.bc part215) part246)
private theorem part280 : Route 3 5 7 0 16 3 6 :=
  (Route.bc (Route.split 3 7 2 3 0 0 5 11 3 3 3 (Route.bc (Route.ab part233)) (Route.bc (Route.ab part279))))
private theorem part281 : Route 5 5 7 1 3 15 10 :=
  (Route.bc (Route.split 5 7 2 3 1 0 0 3 4 6 15 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part280))))
private theorem part282 : Route 5 7 7 2 3 14 14 :=
  (Route.split 5 7 2 5 1 1 0 3 4 10 14 (Route.bc (Route.ab part46)) (Route.bc part281))
private theorem part283 : Route 7 7 9 5 24 24 0 :=
  (Route.split 7 7 4 5 3 2 10 14 10 14 0 (Route.bc (Route.ab part278)) (Route.bc (Route.ab part282)))
private theorem part284 : Route 7 9 14 9 50 0 20 :=
  (Route.split 7 9 7 7 4 5 26 24 0 0 20 (Route.bc (Route.ab part269)) (Route.bc part283))
private theorem part285 : Route 9 12 14 15 0 44 35 :=
  (Route.bc (Route.split 9 14 5 7 6 9 0 0 15 20 44 (Route.bc (Route.ab part251)) (Route.bc (Route.ab part284))))
private theorem part286 : Route 9 12 26 27 0 83 23 :=
  (Route.split 9 12 12 14 12 15 0 0 39 44 23 (Route.bc part230) part285)
private theorem part287 : Route 9 23 26 51 0 59 45 :=
  (Route.bc (Route.split 9 26 11 12 24 27 0 0 22 23 59 (Route.bc part229) (Route.bc part286)))
private theorem part288 : Route 9 23 51 96 0 121 0 :=
  (Route.split 9 23 25 26 45 51 0 0 62 59 0 part209 part287)
private theorem part289 : Route 2 2 13 0 2 11 2 :=
  (Route.split 2 2 6 7 0 0 1 1 5 6 2 part72 part39)
private theorem part290 : Route 2 3 6 1 0 5 2 :=
  (Route.split 2 3 3 3 0 1 0 0 3 2 2 part74 part91)
private theorem part291 : Route 2 3 13 1 3 10 2 :=
  (Route.split 2 3 6 7 1 0 0 3 5 5 2 part290 part233)
private theorem part292 : Route 2 5 13 1 5 10 4 :=
  (Route.bc (Route.split 2 13 2 3 0 1 2 3 2 2 10 (Route.bc part289) (Route.bc part291)))
private theorem part293 : Route 2 4 6 0 12 0 4 :=
  (Route.ab (Route.bc (Route.split 4 6 1 1 0 0 0 0 2 2 12 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part114)))))
private theorem part294 : Route 2 6 7 0 21 7 0 :=
  (Route.split 2 6 3 4 0 0 9 12 3 4 0 (Route.bc part99) (Route.bc part293))
private theorem part295 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part88 part44)
private theorem part296 : Route 2 7 7 1 21 0 6 :=
  (Route.bc (Route.split 2 7 3 4 0 1 9 12 3 3 0 (Route.bc part295) (Route.bc part276)))
private theorem part297 : Route 2 7 13 1 42 0 6 :=
  (Route.split 2 7 6 7 0 1 21 21 0 0 6 (Route.bc part294) part296)
private theorem part298 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part215) (Route.bc part215))
private theorem part299 : Route 3 6 7 1 19 8 1 :=
  (Route.split 3 6 3 4 0 1 10 9 3 5 1 (Route.bc (Route.ab part298)) (Route.bc part79))
private theorem part300 : Route 3 4 7 2 14 1 2 :=
  (Route.split 3 4 3 4 1 1 5 9 1 0 2 (Route.bc (Route.ab part78)) part16)
private theorem part301 : Route 3 7 7 3 20 0 6 :=
  (Route.bc (Route.split 3 7 3 4 1 2 6 14 4 2 0 (Route.bc (Route.ab part219)) (Route.bc part300)))
private theorem part302 : Route 3 7 13 4 39 1 5 :=
  (Route.split 3 7 6 7 1 3 19 20 1 0 5 (Route.bc part299) part301)
private theorem part303 : Route 5 7 13 5 38 1 11 :=
  (Route.ab (Route.bc (Route.split 7 13 2 3 1 4 0 1 6 5 38 (Route.bc (Route.ab part297)) (Route.bc (Route.ab part302)))))
private theorem part304 : Route 5 9 13 6 48 0 15 :=
  (Route.bc (Route.split 5 13 2 7 1 5 10 38 4 11 0 (Route.bc (Route.ab part292)) (Route.bc part303)))
private theorem part305 : Route 9 10 13 12 0 42 30 :=
  (Route.bc (Route.split 9 13 5 5 6 6 0 0 15 15 42 (Route.bc (Route.ab part304)) (Route.bc (Route.ab part304))))
private theorem part306 : Route 2 2 13 0 1 12 2 :=
  (Route.split 2 2 6 7 0 0 0 1 6 6 2 part125 part39)
private theorem part307 : Route 2 2 13 1 1 11 1 :=
  (Route.split 2 2 6 7 0 1 1 0 5 6 1 part72 part275)
private theorem part308 : Route 2 4 13 1 2 11 3 :=
  (Route.bc (Route.split 2 13 2 2 0 1 1 1 2 1 11 (Route.bc part306) (Route.bc part307)))
private theorem part309 : Route 2 6 13 1 3 11 5 :=
  (Route.bc (Route.split 2 13 2 4 0 1 1 2 2 3 11 (Route.bc part306) (Route.bc part308)))
private theorem part310 : Route 2 3 10 0 15 0 3 :=
  (Route.split 2 3 4 6 0 0 6 9 0 0 3 part44 part99)
private theorem part311 : Route 1 2 10 0 10 0 1 :=
  (Route.split 1 2 5 5 0 0 5 5 0 0 1 part136 part136)
private theorem part312 : Route 1 4 10 0 20 0 2 :=
  (Route.bc (Route.split 1 10 2 2 0 0 10 10 1 1 0 (Route.bc part311) (Route.bc part311)))
private theorem part313 : Route 2 4 10 0 20 0 4 :=
  (Route.ab (Route.bc (Route.split 4 10 1 1 0 0 0 0 2 2 20 (Route.bc (Route.ab part312)) (Route.bc (Route.ab part312)))))
private theorem part314 : Route 2 7 10 0 35 0 7 :=
  (Route.bc (Route.split 2 10 3 4 0 0 15 20 3 4 0 (Route.bc part310) (Route.bc part313)))
private theorem part315 : Route 2 3 10 1 12 1 2 :=
  (Route.split 2 3 5 5 0 1 6 6 1 0 2 part95 part182)
private theorem part316 : Route 2 4 10 1 21 1 2 :=
  (Route.split 2 4 4 6 0 1 10 11 0 1 2 part5 part118)
private theorem part317 : Route 2 7 10 2 33 0 4 :=
  (Route.bc (Route.split 2 10 3 4 1 1 12 21 2 2 0 (Route.bc part315) (Route.bc part316)))
private theorem part318 : Route 4 7 10 2 33 0 11 :=
  (Route.ab (Route.bc (Route.split 7 10 2 2 0 2 0 0 7 4 33 (Route.bc (Route.ab part314)) (Route.bc (Route.ab part317)))))
private theorem part319 : Route 6 7 10 2 33 0 18 :=
  (Route.ab (Route.bc (Route.split 7 10 2 4 0 2 0 0 7 11 33 (Route.bc (Route.ab part314)) (Route.bc (Route.ab part318)))))
private theorem part320 : Route 6 7 13 3 41 1 17 :=
  (Route.split 6 7 3 10 1 2 8 33 1 0 17 (Route.bc (Route.ab part299)) part319)
private theorem part321 : Route 6 9 13 4 52 0 22 :=
  (Route.bc (Route.split 6 13 2 7 1 3 11 41 5 17 0 (Route.bc (Route.ab part309)) (Route.bc part320)))
private theorem part322 : Route 6 7 9 4 24 22 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 2 2 11 11 0 0 24 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part69)))))
private theorem part323 : Route 4 7 9 3 25 14 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 1 2 8 6 0 0 25 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part68)))))
private theorem part324 : Route 7 7 9 5 23 25 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 4 2 3 11 14 0 0 23 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part323)))))
private theorem part325 : Route 7 9 13 9 47 0 19 :=
  (Route.split 7 9 6 7 4 5 22 25 0 0 19 (Route.bc (Route.ab part322)) (Route.bc (Route.ab part324)))
private theorem part326 : Route 9 13 13 13 0 41 43 :=
  (Route.split 9 13 6 7 4 9 0 0 22 19 43 (Route.bc (Route.ab part321)) (Route.bc (Route.ab part325)))
private theorem part327 : Route 9 13 23 25 0 73 29 :=
  (Route.split 9 13 10 13 12 13 0 0 30 43 29 (Route.bc part305) (Route.bc part326))
private theorem part328 : Route 2 2 16 1 2 13 1 :=
  (Route.split 2 2 8 8 0 1 1 1 7 6 1 part188 part199)
private theorem part329 : Route 2 3 8 0 3 6 3 :=
  (Route.split 2 3 4 4 0 0 0 3 4 2 3 part167 part232)
private theorem part330 : Route 2 3 8 1 0 7 2 :=
  (Route.split 2 3 4 4 0 1 0 0 4 3 2 part167 part163)
private theorem part331 : Route 2 3 16 1 3 13 2 :=
  (Route.split 2 3 8 8 0 1 3 0 6 7 2 part329 part330)
private theorem part332 : Route 2 5 16 2 5 12 3 :=
  (Route.bc (Route.split 2 16 2 3 1 1 2 3 1 2 12 (Route.bc part328) (Route.bc part331)))
private theorem part333 : Route 4 5 16 4 3 24 6 :=
  (Route.ab (Route.bc (Route.split 5 16 2 2 2 2 12 12 3 3 3 (Route.bc (Route.ab part332)) (Route.bc (Route.ab part332)))))
private theorem part334 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 0 1 1 0 1 2 1 part29 part81)
private theorem part335 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part64)) part101)
private theorem part336 : Route 2 5 5 1 10 1 3 :=
  (Route.bc (Route.split 2 5 2 3 1 0 3 7 1 2 1 (Route.bc (Route.ab part334)) (Route.bc part335)))
private theorem part337 : Route 4 5 5 2 9 1 7 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 0 1 4 3 9 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part336)))))
private theorem part338 : Route 2 5 12 0 30 0 5 :=
  (Route.split 2 5 6 6 0 0 15 15 0 0 5 part126 part126)
private theorem part339 : Route 2 3 12 1 3 9 2 :=
  (Route.split 2 3 6 6 0 1 3 0 4 5 2 part89 part290)
private theorem part340 : Route 3 3 12 0 4 20 3 :=
  (Route.split 3 3 6 6 0 0 2 2 10 10 3 part298 part298)
private theorem part341 : Route 3 5 12 1 29 3 5 :=
  (Route.bc (Route.split 3 12 2 3 1 0 9 20 2 3 3 (Route.bc (Route.ab part339)) (Route.bc (Route.ab part340))))
private theorem part342 : Route 5 5 12 1 3 29 10 :=
  (Route.bc (Route.split 5 12 2 3 0 1 0 3 5 5 29 (Route.bc (Route.ab part338)) (Route.bc (Route.ab part341))))
private theorem part343 : Route 5 5 16 3 4 36 8 :=
  (Route.split 5 5 4 12 2 1 1 3 7 29 8 (Route.bc (Route.ab part337)) part342)
private theorem part344 : Route 5 9 16 7 60 0 14 :=
  (Route.bc (Route.split 5 16 4 5 4 3 24 36 6 8 0 (Route.bc (Route.ab part333)) (Route.bc (Route.ab part343))))
private theorem part345 : Route 9 10 16 14 0 53 28 :=
  (Route.bc (Route.split 9 16 5 5 7 7 0 0 14 14 53 (Route.bc (Route.ab part344)) (Route.bc (Route.ab part344))))
private theorem part346 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part8) (Route.bc part8)))
private theorem part347 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part8) (Route.bc part346)))
private theorem part348 : Route 2 3 4 0 3 6 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 3 3 0 0 3 (Route.bc (Route.ab part347)) (Route.bc (Route.ab part347)))))
private theorem part349 : Route 3 3 4 0 3 9 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 0 3 6 0 0 3 (Route.bc (Route.ab part347)) (Route.bc (Route.ab part348)))))
private theorem part350 : Route 3 4 6 0 18 0 3 :=
  (Route.split 3 4 3 3 0 0 9 9 0 0 3 (Route.bc (Route.ab part349)) (Route.bc (Route.ab part349)))
private theorem part351 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part30) (Route.bc part76))
private theorem part352 : Route 3 4 4 1 9 1 2 :=
  (Route.split 3 4 2 2 0 1 6 3 0 1 2 (Route.bc (Route.ab part348)) (Route.bc (Route.ab part351)))
private theorem part353 : Route 3 4 7 1 18 1 2 :=
  (Route.split 3 4 3 4 0 1 9 9 0 1 2 (Route.bc (Route.ab part349)) part352)
private theorem part354 : Route 3 4 13 1 36 1 2 :=
  (Route.split 3 4 6 7 0 1 18 18 0 1 2 part350 part353)
private theorem part355 : Route 4 6 13 2 2 35 4 :=
  (Route.bc (Route.split 4 13 3 3 1 1 1 1 2 2 35 (Route.bc (Route.ab part354)) (Route.bc (Route.ab part354))))
private theorem part356 : Route 4 9 13 3 3 34 6 :=
  (Route.bc (Route.split 4 13 3 6 1 2 1 2 2 4 34 (Route.bc (Route.ab part354)) (Route.bc part355)))
private theorem part357 : Route 2 4 5 0 14 3 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 7 7 0 0 3 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part28))))
private theorem part358 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part18)) (Route.bc part42))
private theorem part359 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part22) part358)
private theorem part360 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 1 2 0 0 0 8 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part359)))))
private theorem part361 : Route 2 5 5 1 15 0 2 :=
  (Route.split 2 5 2 3 0 1 7 8 0 0 2 (Route.bc (Route.ab part28)) (Route.bc part360))
private theorem part362 : Route 2 5 9 1 29 0 2 :=
  (Route.split 2 5 4 5 0 1 14 15 0 0 2 (Route.bc part357) part361)
private theorem part363 : Route 4 5 9 2 28 0 4 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 0 0 2 2 28 (Route.bc (Route.ab part362)) (Route.bc (Route.ab part362)))))
private theorem part364 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part36) part88)
private theorem part365 : Route 2 3 9 0 3 7 3 :=
  (Route.split 2 3 4 5 0 0 0 3 4 3 3 part167 part364)
private theorem part366 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part31)))
private theorem part367 : Route 3 3 5 0 2 3 6 :=
  (Route.split 3 3 2 3 0 0 1 1 1 2 6 (Route.bc (Route.ab part31)) part221)
private theorem part368 : Route 3 3 9 0 3 6 6 :=
  (Route.split 3 3 4 5 0 0 1 2 3 3 6 part366 part367)
private theorem part369 : Route 3 5 9 0 13 3 9 :=
  (Route.bc (Route.split 3 9 2 3 0 0 7 6 3 6 3 (Route.bc (Route.ab part365)) (Route.bc (Route.ab part368))))
private theorem part370 : Route 2 5 6 0 21 0 3 :=
  (Route.split 2 5 2 4 0 0 7 14 0 0 3 (Route.bc (Route.ab part28)) (Route.bc part357))
private theorem part371 : Route 4 5 6 0 21 0 6 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 0 0 3 3 21 (Route.bc (Route.ab part370)) (Route.bc (Route.ab part370)))))
private theorem part372 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part6 part18)
private theorem part373 : Route 1 2 5 0 8 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 4 4 0 0 1 (Route.bc (Route.ab part372)) (Route.bc (Route.ab part372))))
private theorem part374 : Route 1 3 5 0 12 1 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 4 8 0 0 1 (Route.bc (Route.ab part372)) (Route.bc part373)))
private theorem part375 : Route 1 5 6 1 20 0 0 :=
  (Route.split 1 5 3 3 0 1 12 8 0 0 0 (Route.bc part374) (Route.bc part359))
private theorem part376 : Route 3 5 6 1 20 0 3 :=
  (Route.ab (Route.bc (Route.split 5 6 1 2 1 0 0 0 0 3 20 (Route.bc (Route.ab part375)) (Route.bc (Route.ab part370)))))
private theorem part377 : Route 5 5 6 1 0 20 6 :=
  (Route.bc (Route.split 5 6 2 3 0 1 0 0 3 3 20 (Route.bc (Route.ab part370)) (Route.bc (Route.ab part376))))
private theorem part378 : Route 5 6 9 1 0 12 20 :=
  (Route.split 5 6 4 5 0 1 0 0 6 6 20 (Route.bc (Route.ab part371)) (Route.bc part377))
private theorem part379 : Route 5 9 9 1 3 12 29 :=
  (Route.bc (Route.split 5 9 3 6 0 1 3 0 9 20 12 (Route.bc (Route.ab part369)) (Route.bc part378)))
private theorem part380 : Route 5 9 13 3 3 16 27 :=
  (Route.split 5 9 4 9 2 1 0 3 4 12 27 (Route.bc (Route.ab part363)) part379)
private theorem part381 : Route 9 9 13 6 0 50 33 :=
  (Route.ab (Route.bc (Route.split 9 13 4 5 3 3 34 16 6 27 0 (Route.bc (Route.ab part356)) (Route.bc (Route.ab part380)))))
private theorem part382 : Route 9 13 16 15 0 52 41 :=
  (Route.split 9 13 7 9 9 6 0 0 19 33 41 (Route.bc (Route.ab part325)) (Route.bc part381))
private theorem part383 : Route 9 16 23 29 0 69 38 :=
  (Route.split 9 16 10 13 14 15 0 0 28 41 38 (Route.bc part345) (Route.bc part382))
private theorem part384 : Route 9 23 29 54 0 67 44 :=
  (Route.split 9 23 13 16 25 29 0 0 29 38 44 (Route.bc part327) (Route.bc part383))
private theorem part385 : Route 7 9 14 8 52 0 21 :=
  (Route.split 7 9 7 7 4 4 26 26 0 0 21 (Route.bc (Route.ab part269)) (Route.bc (Route.ab part269)))
private theorem part386 : Route 7 9 28 17 102 0 12 :=
  (Route.split 7 9 14 14 8 9 52 50 0 0 12 part385 part284)
private theorem part387 : Route 9 14 28 34 0 85 24 :=
  (Route.bc (Route.split 9 28 7 7 17 17 0 0 12 12 85 (Route.bc (Route.ab part386)) (Route.bc (Route.ab part386))))
private theorem part388 : Route 2 2 14 1 1 12 1 :=
  (Route.split 2 2 7 7 0 1 1 0 6 6 1 part39 part275)
private theorem part389 : Route 2 2 28 1 3 24 1 :=
  (Route.split 2 2 14 14 0 1 2 1 12 12 1 part231 part388)
private theorem part390 : Route 2 4 28 2 6 23 2 :=
  (Route.bc (Route.split 2 28 2 2 1 1 3 3 1 1 23 (Route.bc part389) (Route.bc part389)))
private theorem part391 : Route 4 4 28 4 4 46 4 :=
  (Route.ab (Route.bc (Route.split 4 28 2 2 2 2 23 23 2 2 4 (Route.bc (Route.ab part390)) (Route.bc (Route.ab part390)))))
private theorem part392 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part38) (Route.bc part38)))
private theorem part393 : Route 4 4 5 1 8 8 1 :=
  (Route.split 4 4 2 3 0 1 3 5 4 4 1 (Route.bc (Route.ab part392)) (Route.bc (Route.ab (Route.bc part191))))
private theorem part394 : Route 1 4 5 0 12 2 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 6 6 0 0 2 (Route.bc part20) (Route.bc part20)))
private theorem part395 : Route 2 4 5 0 12 4 0 :=
  (Route.ab (Route.bc (Route.split 4 5 1 1 0 0 2 2 0 0 12 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part394)))))
private theorem part396 : Route 2 4 5 1 7 3 1 :=
  (Route.split 2 4 2 3 0 1 4 3 1 2 1 (Route.bc (Route.ab part115)) (Route.bc part217))
private theorem part397 : Route 2 5 8 1 19 1 3 :=
  (Route.split 2 5 4 4 0 1 12 7 0 1 3 (Route.bc part395) (Route.bc part396))
private theorem part398 : Route 4 5 8 1 19 1 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 0 1 0 1 5 3 19 (Route.bc (Route.ab part241)) (Route.bc (Route.ab part397)))))
private theorem part399 : Route 4 5 12 2 27 2 7 :=
  (Route.split 4 5 4 8 1 1 8 19 1 1 7 (Route.bc part393) part398)
private theorem part400 : Route 4 5 16 2 38 2 7 :=
  (Route.split 4 5 8 8 1 1 19 19 1 1 7 part398 part398)
private theorem part401 : Route 4 5 28 4 65 4 5 :=
  (Route.split 4 5 12 16 2 2 27 38 2 2 5 part399 part400)
private theorem part402 : Route 4 9 28 8 111 0 9 :=
  (Route.bc (Route.split 4 28 4 5 4 4 46 65 4 5 0 (Route.bc (Route.ab part391)) (Route.bc part401)))
private theorem part403 : Route 8 9 28 16 103 0 18 :=
  (Route.ab (Route.bc (Route.split 9 28 4 4 8 8 0 0 9 9 103 (Route.bc (Route.ab part402)) (Route.bc (Route.ab part402)))))
private theorem part404 : Route 9 15 28 33 0 86 30 :=
  (Route.bc (Route.split 9 28 7 8 17 16 0 0 12 18 86 (Route.bc (Route.ab part386)) (Route.bc (Route.ab part403))))
private theorem part405 : Route 9 28 29 67 0 54 52 :=
  (Route.split 9 28 14 15 34 33 0 0 24 30 52 (Route.bc part387) (Route.bc part404))
private theorem part406 : Route 9 29 51 121 0 96 0 :=
  (Route.split 9 29 23 28 54 67 0 0 44 52 0 (Route.bc part384) (Route.bc part405))
private theorem part407 : Route 9 51 52 217 0 0 0 :=
  (Route.split 9 51 23 29 96 121 0 0 0 0 0 (Route.bc part288) (Route.bc part406))
theorem route_9_51_52 : Route 9 51 52 217 0 0 0 := part407

#print axioms inverse_check
#print axioms route_9_51_52
end RectangularH3.SplitRoute25
