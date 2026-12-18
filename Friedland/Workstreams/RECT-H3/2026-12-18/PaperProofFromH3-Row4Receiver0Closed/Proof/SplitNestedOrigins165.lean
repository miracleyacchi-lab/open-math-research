import SplitNestedOriginCore165

namespace RectangularH3.SmallWide.Split165
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split163
open RectangularH3.SmallWide.Split164
noncomputable section

private theorem nested_eval_product
    (E₂ : RecFrame) (x : RawVar 593 66 → ℂ)
    (U : Matrix (Fin 39) (Fin 66) P)
    (hU : U.map (eval x)=labels (fun l k => x (l,k)) (lab roster 0))
    (u : Fin 66 → P) :
    vecMul (eval x ∘ u)
      (literalHeadQuotient (s:=39) (b:=66) E₂ (labels (fun l k => x (l,k)) (lab roster 0))) =
      fun i => eval x (vecMul u (polyHead (b:=66) E₂ U) i) := by
  have hG : (polyHead (b:=66) E₂ U).map (eval x) =
      literalHeadQuotient (s:=39) (b:=66) E₂ (labels (fun l k => x (l,k)) (lab roster 0)) :=
    (eval_polyHead (s:=39) (b:=66) x E₂ U).trans
      (congrArg (fun A : Matrix (Fin 39) (Fin 66) ℂ => literalHeadQuotient (s:=39) (b:=66) E₂ A) hU)
  rw [← hG]
  exact (map_vecMul_cleared (I:=Fin 66) (J:=Fin 27) (eval x) u
      (polyHead (b:=66) E₂ U)).symm

private theorem nested_read_P0 (x : RawVar 593 66 → ℂ) :
    (markRows (b:=66) (lab roster 0)).map (eval x)=
      labels (fun l k => x (l,k)) (lab roster 0) := by
  ext i k
  change eval x (rawPoly (lab roster 0 i) k)=x (lab roster 0 i,k)
  simp only [rawPoly,eval_X]

set_option maxRecDepth 4000 in
/-- The evaluated nested column is exactly the projected physical
middle with the same column index. -/
theorem nested_middle_column
    (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E₂ : RecFrame)
    (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) (D : DonorFrame)
    (x : RawVar 593 66 → ℂ) (s : NestedSeat) (j : Fin 27) :
    let y : ListOf 593 66 := fun l k => x (l,k)
    vecMul (nestedMiddle E₁ E₂ E D y s j) (literalHeadQuotient (s:=39) (b:=66) E₂ (labels y (lab roster 0))) =
      ((receiver39 E₁ E₂ E D (nestedSeat39 s)).map (eval x)).col j := by
  dsimp only
  rcases s with h|t
  · funext i
    simp only [nestedMiddle,nestedSeat39,receiver39,Sum.elim_inl,
      Matrix.col_apply,Matrix.map_apply,nestedMatrix13]
    exact congrFun (nested_eval_product E₂ x Split162.Pilot.P0 (nested_read_P0 x)
      (polyMiddle13 h E₁ E ((axes13 h).symm j))) i
  · funext i
    simp only [nestedMiddle,nestedSeat39,receiver39,Sum.elim_inr,Sum.elim_inl,
      Matrix.col_apply,Matrix.map_apply,Pilot2527.nestedMatrix]
    exact congrFun (nested_eval_product E₂ x Pilot2527.P0 (nested_read_P0 x)
      (Pilot2527.polyMiddle t E₂ D ((Pilot2527.seats t).symm j))) i

/-- Exact projected product for the existing 39-seat matrix API, on the
one common full third assignment. -/
theorem nested_pair_source
    (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E₂ : RecFrame)
    (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) (D : DonorFrame)
    (x : RawVar 593 66 → ℂ)
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 0,
      vecMul (z t.val) G=axis (thirdAssigned 0 t.val))
    (s : NestedSeat) (j : Fin 27) :
    let y : ListOf 593 66 := fun l k => x (l,k)
    pair (vecMul (nestedMiddle E₁ E₂ E D y s j)
      (literalHeadQuotient (s:=39) (b:=66) E₂ (labels y (lab roster 0)))) (vecMul (z (nestedPhys s j)) G) =
      pair (((receiver39 E₁ E₂ E D (nestedSeat39 s)).map (eval x)).col j)
        (axis (seatLabel39 (nestedSeat39 s))) := by
  have ht : nestedSlot s=seatLabel39 (nestedSeat39 s) := by rcases s with h|t <;> rfl
  exact congrArg₂ pair (nested_middle_column E₁ E₂ E D x s j)
    ((nestedPhys_third z G hfull s j).trans (congrArg axis ht))

#print axioms nested_middle_column
#print axioms nested_pair_source
end
end RectangularH3.SmallWide.Split165
