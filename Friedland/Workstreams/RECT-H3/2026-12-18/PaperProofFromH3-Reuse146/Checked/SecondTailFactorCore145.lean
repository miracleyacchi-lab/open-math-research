import SecondFlatEndpoint144

namespace RectangularH3.Second.TailFlat145
open Matrix

abbrev lastK : Fin 181 := ⟨180, by decide⟩
abbrev lastT : Fin 242 := ⟨241, by decide⟩
abbrev tailI (u : Fin 11) : Fin 13 := Fin.castLE (by decide) u
abbrev select (u : Fin 11) : Fin 35 := Fin.castAdd 22 (tailI u)
def tailLeft : Matrix (Fin 11) (Fin 13 × Fin 22) (ZMod 1009) :=
  (ownArm (x181 lastT) (y181 lastT)).submatrix (fun u => Sum.inl (tailI u)) id

abbrev FlatW := Matrix (Fin 286) (Fin 44) (ZMod 1009)
abbrev SliceH := Fin 181 → Matrix (Fin 44) (Fin 11) (ZMod 1009)

set_option maxRecDepth 10000 in
/-- Relate the exact selected rows of the actual singleton-owner contraction
to the factored expression that only touches the necessary rows and slice. -/
theorem tailFactor (W : FlatW) (H : SliceH) :
    (ownerLastFlat181 W H).submatrix select id =
      ((tailLeft * W.submatrix pairRow181.symm id) * H lastK) := by
  let Y : Matrix (Fin 13 ⊕ Fin 22) (Fin 13 × Fin 22) (ZMod 1009) :=
    ownArm (x181 lastT) (y181 lastT)
  let Z : Matrix (Fin 13 × Fin 22) (Fin 44) (ZMod 1009) :=
    W.submatrix pairRow181.symm id
  let D : Matrix (Fin 13 × Fin 22)
      ({k : Fin 181 // owner181 k = ⟨60, by decide⟩} × Fin 11) (ZMod 1009) :=
    fun i kd => (Z * H kd.1.val) i kd.2
  have hrow : armRow181 ∘ select = fun i : Fin 11 => Sum.inl (tailI i) := by
    funext i
    exact finSumFinEquiv_symm_apply_castAdd (tailI i)
  have hD : D.submatrix id lastBlockEquiv181 = Z * H lastK := rfl
  change ((Y * D).submatrix armRow181 lastBlockEquiv181).submatrix select id = _
  rw [Matrix.submatrix_submatrix, Function.comp_id, hrow]
  have e := (Matrix.submatrix_mul_equiv Y D (fun i : Fin 11 => Sum.inl (tailI i))
    (Equiv.refl (Fin 13 × Fin 22)) lastBlockEquiv181).symm
  change (Y * D).submatrix (fun i : Fin 11 => Sum.inl (tailI i)) lastBlockEquiv181 =
    Y.submatrix (fun i : Fin 11 => Sum.inl (tailI i)) id * D.submatrix id lastBlockEquiv181 at e
  rw [e, hD, ← Matrix.mul_assoc]
  rfl

#print axioms tailFactor
end RectangularH3.Second.TailFlat145
