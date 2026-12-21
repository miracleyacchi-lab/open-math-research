import BandMixedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^27
private def uTape : Nat := 0xda0fa0d219d43966b8c1c0078fb4714ce4b1fc06bcf89af10ef2add1ae8a0ae721f28eb29da25e4f4b28cc741c7a54f07d75929785b96bcdde9ce0145089cb653284aa9b928f7a27c4689e48c0120f1c22d020560417e0182761d024caa45d444279b4d6e4fcafa311d71b17c6aceb3cdfa5dbe8d883e3ea252d0fb19320df58ab815e9dd7112fbdfd48af03e0abe79305a713dfa6d1
private def qTape : Nat := 0x36301aee8d9286bbb35cb1c644dbea6fc536c91adf0e34468af371918e3cd6d07ac4383720b40cf5a64a538de9a940e9a664733b599b468daea6e833dff9a2dcca6e6d5a36869f434ceca7a09365c1b7b8d516776839ab1ac50e4d869f233fa1ac04f15c72a936fb9c9a4d5c2714c38019db68d9446784364f9cd8cd544661035529a1ece7a27946356f99600e32c809b33d119ee4d43270c63c9899e4cdd4c6d96368e1ba58db645de43a9c9c620d83e6a483710a05e4cdf66b8e388a1bcbce3e86ec534139a768c7b6714032bc1ad84c6b86caf3ccd9b0fcead4754a36451d768cc1a6fad369818af0e63a64a634ec1e0a0c1f0601c329d1b854e1246877
def leftRow (i : Dt × Qt) : Nat := readWord uTape 10 (24*i.1.val+i.2.val) % 1009
private def target (t : Ot) (k : Gt) : Nat := if t = 0 ∧ k=0 then 1 else 0
private def quotient (t : Ot) (k : Gt) : Nat := readWord qTape 17 (10*t.val+k.val)
private def aNat (i : Dt × Qt) (t : Ot) (k : Gt) : Nat :=
  ((donorReduced1522 L H pi eta) i (t,k)).val
private theorem aCast (i : Dt × Qt) (t : Ot) (k : Gt) :
    (aNat i t k : ZMod 1009) = donorReduced1522 L H pi eta i (t,k) :=
  ZMod.natCast_zmod_val _
private theorem aBound (i : Dt × Qt) (t : Ot) (k : Gt) : aNat i t k ≤ 1008 :=
  Nat.le_of_lt_succ (ZMod.val_lt _)
private theorem packedD0 : ∀ b : Fin 2,
    let t : Ot := Fin.castLE (by decide : 2≤12) b
    (∑ i : Dt × Qt, leftRow i * pack β (List.ofFn (aNat i t))) =
    pack β (List.ofFn (target t)) + 1009 * pack β (List.ofFn (quotient t)) := by
  decide +kernel

theorem band_first_left_inverse_two_marks1522 (b : Fin 2) (k : Gt) :
    let t : Ot := Fin.castLE (by decide : 2≤12) b
    (∑ i : Dt × Qt, (leftRow i : ZMod 1009) * donorReduced1522 L H pi eta i (t,k)) =
      if t=0 ∧ k=0 then 1 else 0 := by
  let t : Ot := Fin.castLE (by decide : 2≤12) b
  have hh := zmod_product_row_of_exact_pack (B:=β) (p:=1009) (by decide)
    leftRow (fun i => aNat i t) (target t) (quotient t)
  have hb (j : Gt) : (∑ i : Dt × Qt, leftRow i * aNat i t j) < β := by
    calc
      _ ≤ ∑ _ : Dt × Qt, 1008*1008 := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (aBound _ _ _)
      _ = 120*(1008*1008) := by simp
      _ < β := by decide
  have htarget (j : Gt) : target t j < 1009 := by unfold target; split <;> decide
  have hcarry (j : Gt) : target t j + 1009*quotient t j < β := by
    have hq : quotient t j < 2^17 := Nat.mod_lt _ (by decide)
    change _ < 134217728
    unfold target
    split <;> omega
  simpa only [aCast,target,Nat.cast_ite,Nat.cast_zero,Nat.cast_one] using
    hh hb htarget hcarry (packedD0 b) k

#print axioms band_first_left_inverse_two_marks1522
end
end RectangularH3.BandCoordinate.Mixed1522
