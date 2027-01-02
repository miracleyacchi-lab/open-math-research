import U2Field16
import U2G147
namespace RectangularH3.U2Jan.Sixteen
open Binary
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def lane (x i : ℕ) : E := ⟨⟨row 4 i x, row_lt 4 i x⟩⟩
def choose (m x j y : ℕ) : ℕ := flags m 4 (x >>> j) * y

theorem extVal {x y : E} (h : val x=val y) : x=y := by
  cases x;cases y
  exact congrArg E.mk (Fin.ext h)

theorem plusLane (x y i : ℕ) : lane (x ^^^ y) i=lane x i+lane y i := by
  apply extVal
  rw [(table_correct (lane x i).n (lane y i).n).2]
  change row 4 i (x ^^^ y)=row 4 i x ^^^ row 4 i y
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  by_cases hj : j<4
  · rw [row_read hj,row_read hj,row_read hj]
    exact Nat.testBit_xor _ _ _
  have hi (z : ℕ) : (row 4 i z).testBit j=false := by
    rw [row,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_false hj,Bool.and_false]
  rw [hi,hi,hi];rfl

theorem chooseLane {m i j : ℕ} (hi : i<m) (hj : j<4) (x : ℕ) (y : Fin 16) :
    lane (choose m x j y.val) i = if (val (lane x i)).testBit j then ⟨y⟩ else 0 := by
  apply extVal
  have h (k : ℕ) (hk : k<4) :
      (row 4 i (choose m x j y.val)).testBit k =
        ((val (lane x i)).testBit j && y.val.testBit k) := by
    unfold choose
    rw [row_read hk,flags_read hi hk (show y.val<2^4 from y.isLt),
        Nat.testBit_shiftRight,Nat.add_comm j]
    change _ = ((row 4 i x).testBit j && _)
    rw [row_read hj];rfl
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k<4
  · change (row 4 i (choose m x j y.val)).testBit k=_
    rw [h k hk]
    cases e : (val (lane x i)).testBit j <;> simp [val,fromNat,show (0:E)=fromNat 0 from rfl]
  have van (z : E) : (val z).testBit k=false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (show val z<2^4 from z.n.isLt)
       (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt hk)))
  rw [van,van]

def mulWord (m x : ℕ) (y : E) :=
  let z := fromNat 2
  choose m x 0 (val y) ^^^ choose m x 1 (val (z*y)) ^^^
  choose m x 2 (val (z*(z*y))) ^^^ choose m x 3 (val (z*(z*(z*y))))

theorem basis_product : ∀ p q : Fin 16,
    let z := fromNat 2
    let y : E := ⟨q⟩
    (if p.val.testBit 0 then y else 0) +
    (if p.val.testBit 1 then z*y else 0) +
    (if p.val.testBit 2 then z*(z*y) else 0) +
    (if p.val.testBit 3 then z*(z*(z*y)) else 0) = (⟨p⟩:E)*y := by decide +kernel

theorem lane_mul {m i : ℕ} (hi : i<m) (x : ℕ) (y : E) :
    lane (mulWord m x y) i=lane x i*y := by
  unfold mulWord val
  dsimp only
  rw [plusLane,plusLane,plusLane,chooseLane hi (by decide : 0<4),
    chooseLane hi (by decide : 1<4),chooseLane hi (by decide : 2<4),
    chooseLane hi (by decide : 3<4)]
  exact basis_product (lane x i).n y.n

theorem lane_zero (i : ℕ) : lane 0 i=0 := by
  apply extVal
  change row 4 i 0=0
  simp [row]

def eliminate (m u v j : ℕ) :=
  u ^^^ mulWord m v (lane u j * reciprocal (lane v j))

theorem lane_eliminate {m i : ℕ} (hi : i<m) (u v j : ℕ) :
    lane (eliminate m u v j) i=lane u i+lane v i*(lane u j*reciprocal (lane v j)) := by
  rw [eliminate,plusLane,lane_mul hi]

theorem clears {m j : ℕ} (hj : j<m) (u v : ℕ) (nz : lane v j≠0) :
    lane (eliminate m u v j) j=0 := by
  rw [lane_eliminate hj,mul_left_comm,(oneStep (lane v j).n).2.2.2.2.resolve_left nz,mul_one]
  exact (oneStep (lane u j).n).2.2.2.1

#print axioms lane_mul
#print axioms clears
end RectangularH3.U2Jan.Sixteen
