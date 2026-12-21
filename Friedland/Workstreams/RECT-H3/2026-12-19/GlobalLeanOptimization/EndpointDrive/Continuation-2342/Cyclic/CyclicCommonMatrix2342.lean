import CyclicPhysicalRaw2342

namespace RectangularH3.G29OneTarget
open MvPolynomial Matrix
open scoped BigOperators

abbrev CyclicColumn2342 := ArmIndex 25 47 75 608 ⊕
  ((Σ i : Fin 25, Fin (M i.val) × Fin (M i.val)) ⊕
     (Σ i : Fin 25, Fin (M i.val) × JIdx2320 i))

variable {G : Type*} [DecidableEq G]
variable (A : ∀ i : Fin 25, Fin (M i.val) → G)
variable (center : Fin 25 → G → ℂ) (speed : ∀ i : Fin 25, Fin (M i.val) → ℂ)
variable (V : Fin 25 → G → Fin 25 → ℂ)

noncomputable def cyclicBaseMatrix2342 : Matrix (TensorIndex 25 47 75) (ArmIndex 25 47 75 608)
    (MvPolynomial RawCyclic2342 ℂ) :=
  tangentMatrix (cyclicRawX2342 A center speed V) (fun p l => MvPolynomial.X (yi2342 p l)) (fun p l => MvPolynomial.X (zi2342 p l))

noncomputable def cyclicHeadMatrix2342 (i : Fin 25) (u j : Fin (M i.val))
    (q : TensorIndex 25 47 75) : MvPolynomial RawCyclic2342 ℂ :=
  predecessorHead2320 (nativeLabel i) (rowDirection2320 (ownerNext2320 i)) (A i) (center i) (speed i)
    (V i) eta2342 theta2342 yi2342 zi2342 u j q

noncomputable def cyclicTailMatrix2342 (i : Fin 25) (u : Fin (M i.val)) (w : JIdx2320 i)
    (q : TensorIndex 25 47 75) : MvPolynomial RawCyclic2342 ℂ :=
  compensatedTailRaw2320 (nativeLabel i) (nativeLabel (ownerNext2320 i))
    (A i) (center i) (speed i) (V i) eta2342 eps2342 yi2342 zi2342
    (cyclicTilt2342 A center speed V (ownerNext2320 i)) u
    (nativeWeight2320 (fun p l => MvPolynomial.X (yi2342 p l)) i (Pi.single w 1))
    (nativeCompensation2320 (fun p l => MvPolynomial.X (yi2342 p l)) i (Pi.single w 1)) q

noncomputable def cyclicCommonMatrix2342 : Matrix
    (TensorIndex 25 47 75) CyclicColumn2342 (MvPolynomial RawCyclic2342 ℂ) :=
  fun q j => match j with
  | .inl j => cyclicBaseMatrix2342 A center speed V q j
  | .inr (.inl ⟨i,u,j⟩) => cyclicHeadMatrix2342 A center speed V i u j q
  | .inr (.inr ⟨i,u,w⟩) => cyclicTailMatrix2342 A center speed V i u w q

omit [DecidableEq G] in
theorem cyclic_base_eval2342 (t : RawCyclic2342 → ℂ) (p : TensorIndex 25 47 75)
    (j : ArmIndex 25 47 75 608) :
    eval t (cyclicBaseMatrix2342 A center speed V p j) =
      tangentMatrix (cyclicX2342 A center speed V t)
        (fun p l => t (yi2342 p l)) (fun p l => t (zi2342 p l)) p j := by
  rw [show cyclicX2342 A center speed V t = fun p l => eval t (cyclicRawX2342 A center speed V p l) from rfl]
  have h := tangentMatrix_map (eval t) (cyclicRawX2342 A center speed V)
    (fun p l => MvPolynomial.X (yi2342 p l)) (fun p l => MvPolynomial.X (zi2342 p l))
  simpa only [Matrix.map_apply, eval_X, cyclicBaseMatrix2342] using
    congrFun (congrFun h p) j

#print axioms cyclic_base_eval2342
end RectangularH3.G29OneTarget
