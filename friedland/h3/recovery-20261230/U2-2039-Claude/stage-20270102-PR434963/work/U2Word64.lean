import U2Sweep16
namespace RectangularH3.U2Jan.Sixteen
open Binary
set_option Elab.async false
set_option maxHeartbeats 5000000

/-- The 16 parallel digits in Rank16.cpp. The argument is read through
    its low 64 bits. -/
def maskLow : ℕ := 0x7777777777777777
def xtime64 (x : ℕ) :=
    ((x &&& maskLow) <<< 1) ^^^ (((x >>> 3) &&& 0x1111111111111111)*3)

theorem separator : ∀ i : Fin 16, maskLow.testBit (i.val*4-1)=true → i.val=0 := by
  decide +kernel
theorem within : ∀ i : Fin 16, ∀ j : Fin 3, maskLow.testBit (i.val*4+j.val)=true := by
  decide +kernel

theorem low_spec : ∀ x : Fin 16, ∀ j : Fin 4,
    ((x.val &&& 7) <<< 1).testBit j.val =
      (decide (1≤j.val) && x.val.testBit (j.val-1)) := by decide +kernel

theorem part (x : ℕ) (i : Fin 16) :
    lane ((x &&& maskLow) <<< 1) i.val = fromNat ((val (lane x i.val) &&& 7) <<< 1) := by
  apply extVal
  let y := (lane x i.val).n
  change row 4 i.val ((x &&& maskLow) <<< 1) = ((y.val &&& 7) <<< 1) % 2^4
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases hj : j<4
  · rw [row_read hj,decide_eq_true hj,Bool.true_and,low_spec y ⟨j,hj⟩,rc,
      Nat.testBit_shiftLeft,Nat.testBit_and]
    change _ = (decide (1≤j) && (row 4 i.val x).testBit (j-1))
    by_cases eq : j=0
    · subst j
      rw [Nat.add_zero]
      cases e : maskLow.testBit (i.val*4-1) with
      | false => simp
      | true => simp [separator i e]
    have e := within i ⟨j-1,by omega⟩
    change maskLow.testBit (i.val*4+(j-1))=true at e
    rw [show i.val*4+j-1=i.val*4+(j-1) by omega,e,Bool.and_true,
      row_read (show j-1<4 by omega),rc,decide_eq_true (show i.val*4+j≥1 by omega),
      decide_eq_true (show 1≤j by omega)]
  rw [row,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_false hj,Bool.and_false,Bool.false_and]

theorem digit_poly : ∀ x : Fin 16,
    fromNat ((x.val &&& 7) <<< 1) + (if x.val.testBit 3 then fromNat 3 else 0) =
      fromNat 2 * (⟨x⟩:E) := by decide +kernel

theorem xtime64_correct (x : ℕ) (i : Fin 16) :
    lane (xtime64 x) i.val = fromNat 2 * lane x i.val := by
  change lane (((x &&& maskLow) <<< 1) ^^^ choose 16 x 3 3) i.val=_
  rw [plusLane,part,chooseLane i.isLt (by decide : 3<4) x ⟨3,by decide⟩]
  exact digit_poly (lane x i.val).n

theorem xor64_correct (x y : ℕ) (i : Fin 16) :
    lane ((x ^^^ y)%2^64) i.val=lane x i.val+lane y i.val := by
  rw [←plusLane]
  apply extVal
  change row 4 i.val ((x ^^^ y)%2^64) = row 4 i.val (x ^^^ y)
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<4
  · rw [row_read hj,row_read hj,rc,rc,Nat.testBit_mod_two_pow,
        decide_eq_true (show i.val*4+j<64 by omega),Bool.true_and]
  simp only [row,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_false hj,Bool.and_false]
#print axioms xtime64_correct
#print axioms xor64_correct
end RectangularH3.U2Jan.Sixteen
