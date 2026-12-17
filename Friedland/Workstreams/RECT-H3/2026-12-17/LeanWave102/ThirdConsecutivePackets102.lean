import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Lean.Elab.Tactic.Omega

namespace RectangularH3.EarlyTransport46

/-- The last packet absorbs the remainder; every other packet has size `P`. -/
def ThirdPacketKey102 (M P : Nat) := Fin (M / P - 1) ⊕ Unit

def thirdPacketSize102 (M P : Nat) : ThirdPacketKey102 M P → Nat
  | .inl _ => P
  | .inr _ => P + M % P

def thirdPacketStart102 (M P : Nat) : ThirdPacketKey102 M P → Nat
  | .inl k => k.val * P
  | .inr _ => (M / P - 1) * P

theorem third_packet_sizes102 {M P : Nat} (hP : 0 < P) (k : ThirdPacketKey102 M P) :
    P ≤ thirdPacketSize102 M P k ∧ thirdPacketSize102 M P k ≤ 2 * P - 1 := by
  have hr := Nat.mod_lt M hP
  cases k <;> simp only [thirdPacketSize102] <;> omega

private theorem third_packet_total102 {M P : Nat} (hP : 0 < P) (hM : P ≤ M) :
    (M / P - 1) * P + (P + M % P) = M := by
  have hq : 1 ≤ M / P := (Nat.le_div_iff_mul_le hP).2 (by simpa using hM)
  have he : M / P - 1 + 1 = M / P := by omega
  have hm := congrArg (fun n => n * P) he
  simp only [Nat.add_mul, Nat.one_mul] at hm
  have hd := Nat.div_add_mod M P
  rw [Nat.mul_comm P (M/P)] at hd
  omega

/-- Actual positions, including all original positions in the final packet. -/
def thirdPacketPositions102 {M P : Nat} (hP : 0 < P) (hM : P ≤ M) :
    (Σ k : ThirdPacketKey102 M P, Fin (thirdPacketSize102 M P k)) ≃ Fin M :=
  (Equiv.sumSigmaDistrib (fun k : ThirdPacketKey102 M P => Fin (thirdPacketSize102 M P k))).trans
    ((Equiv.sumCongr
      ((Equiv.sigmaEquivProd (Fin (M/P-1)) (Fin P)).trans finProdFinEquiv)
      ((Equiv.sigmaEquivProd Unit (Fin (P+M%P))).trans (Equiv.punitProd _))).trans
      (finSumFinEquiv.trans (finCongr (third_packet_total102 hP hM))))

theorem third_packet_position_val102 {M P : Nat} (hP : 0 < P) (hM : P ≤ M)
    (k : ThirdPacketKey102 M P) (i : Fin (thirdPacketSize102 M P k)) :
    (thirdPacketPositions102 hP hM ⟨k,i⟩).val = thirdPacketStart102 M P k + i.val := by
  cases k with
  | inl k =>
    change i.val + P * k.val = k.val * P + i.val
    rw [Nat.mul_comm P, Nat.add_comm]
  | inr k => rfl

#print axioms third_packet_sizes102
#print axioms third_packet_position_val102
end RectangularH3.EarlyTransport46
