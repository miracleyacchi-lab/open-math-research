import ThirdConsecutivePackets102

namespace RectangularH3.EarlyTransport46

/-- Put the m mod 3 units in distinct size-four packets, never in one
size-five packet. Every other packet has size three. -/
def ThirdShortKey103 (M : Nat) := Fin (M%3) ⊕ Fin (M/3-M%3)

def thirdShortSize103 (M : Nat) : ThirdShortKey103 M → Nat
  | .inl _ => 4
  | .inr _ => 3

def thirdShortStart103 (M : Nat) : ThirdShortKey103 M → Nat
  | .inl k => k.val*4
  | .inr k => (M%3)*4+k.val*3

theorem third_short_size103 (M : Nat) (k : ThirdShortKey103 M) :
    3 ≤ thirdShortSize103 M k ∧ thirdShortSize103 M k ≤ 4 := by
  cases k <;> simp [thirdShortSize103]

private theorem third_short_total103 {M : Nat} (hM : 6≤M) :
    (M%3)*4+(M/3-M%3)*3=M := by omega

def thirdShortPositions103 {M : Nat} (hM : 6≤M) :
    (Σ k : ThirdShortKey103 M, Fin (thirdShortSize103 M k)) ≃ Fin M :=
  (Equiv.sumSigmaDistrib (fun k : ThirdShortKey103 M => Fin (thirdShortSize103 M k))).trans
    ((Equiv.sumCongr
      ((Equiv.sigmaEquivProd (Fin (M%3)) (Fin 4)).trans finProdFinEquiv)
      ((Equiv.sigmaEquivProd (Fin (M/3-M%3)) (Fin 3)).trans finProdFinEquiv)).trans
      (finSumFinEquiv.trans (finCongr (third_short_total103 hM))))

theorem third_short_position103 {M : Nat} (hM : 6≤M)
    (k : ThirdShortKey103 M) (i : Fin (thirdShortSize103 M k)) :
    (thirdShortPositions103 hM ⟨k,i⟩).val = thirdShortStart103 M k + i.val := by
  cases k with
  | inl k =>
    change i.val+4*k.val=k.val*4+i.val
    omega
  | inr k =>
    change (M%3)*4+(i.val+3*k.val)=(M%3)*4+k.val*3+i.val
    omega

#print axioms third_short_position103
end RectangularH3.EarlyTransport46
