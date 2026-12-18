import SplitPilotRawChart161
import SplitUnitSeat162

namespace RectangularH3.SmallWide.Split162.Pilot
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split160.Pilot09 RectangularH3.SmallWide.Split161.Pilot09
noncomputable section
abbrev P := MvPolynomial (RawVar 593 66) ℂ
abbrev J9 := Repair ⊕ Fin 12

def P13 : Matrix (Fin 40) (Fin 66) P := markRows (lab roster donor)
def P14 : Matrix (Fin 40) (Fin 66) P := markRows (lab roster (next donor))
def P0 : Matrix (Fin 39) (Fin 66) P := markRows (lab roster 0)

def polyMiddle9 (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) :
    J9 → Fin 66 → P
  | .inl (.inl j) => P13 (unit j)
  | .inl (.inr j) => vecMul
      (fun i : Fin 40 => if i.val < 15 then donorFrame E (P13*polyHead (b:=66) E₁ P14) (survivor j) i else 0)
      P13
  | .inr j => rawPoly (completion j)

def nestedMatrix9 (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E₂ : Fin 39 ⊕ Fin 27 ≃ Fin 66)
    (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) : Matrix (Fin 27) (Fin 27) P := fun i j =>
  vecMul (polyMiddle9 E₁ E (seatAxis.symm j)) (polyHead (b:=66) E₂ P0) i

theorem eval_polyMiddle9 (y : ListOf 593 66)
    (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) (j : J9) :
    (fun i => eval (fun x => y x.1 x.2) (polyMiddle9 E₁ E j i)) =
      match j with
      | .inl u => vecMul (repairCoeffs E (owner13 y * literalHeadQuotient E₁ (head14 y)) u) (owner13 y)
      | .inr u => y (completion u) := by
  let p : RawVar 593 66 → ℂ := fun x => y x.1 x.2
  have h13 : P13.map (eval p)=owner13 y := by
    ext i k; change eval p (rawPoly (lab roster donor i) k)=_
    simp only [rawPoly,eval_X]; rfl
  have h14 : P14.map (eval p)=head14 y := by
    ext i k; change eval p (rawPoly (lab roster (next donor) i) k)=_
    simp only [rawPoly,eval_X]; rfl
  rcases j with (j|j)|j
  · funext i
    change eval p (rawPoly (lab roster donor (unit j)) i) =
      vecMul (Pi.single (unit j) 1) (owner13 y) i
    rw [Matrix.single_one_vecMul]
    simp only [rawPoly,eval_X]; rfl
  · let B := P13*polyHead (b:=66) E₁ P14
    change eval p ∘ (vecMul
      (fun i : Fin 40 => if i.val < 15 then donorFrame E B (survivor j) i else 0) P13) =
      vecMul (coreMask 15 (donorFrame E (owner13 y*literalHeadQuotient E₁ (head14 y)) (survivor j))) (owner13 y)
    rw [map_vecMul_cleared,h13]
    have hB : B.map (eval p)=owner13 y*literalHeadQuotient E₁ (head14 y) := by
      unfold B
      rw [Matrix.map_mul,eval_polyHead,h13,h14]
    have he : (donorFrame E B).map (eval p) =
        donorFrame E (owner13 y*literalHeadQuotient E₁ (head14 y)) := by
      rw [map_donorFrame,hB]
    congr 1
    funext i
    change eval p (if i.val < 15 then donorFrame E B (survivor j) i else 0) = _
    by_cases hi : i.val<15
    · rw [if_pos hi]
      have hh := congrFun (congrFun he (survivor j)) i
      exact hh.trans (by simp [coreMask,hi])
    · rw [if_neg hi,map_zero]
      simp [coreMask,hi]
  · funext i
    change eval p (rawPoly (completion j) i) = y (completion j) i
    simp only [rawPoly,eval_X]; rfl

set_option maxRecDepth 5000 in
theorem nested9_local_matrix :
    ∃ E₁ E₂ E, ∃ p : RawVar 593 66 → ℂ,
      Function.Surjective ((nestedMatrix9 E₁ E₂ E).map (eval p)).mulVec := by
  obtain ⟨E₁,E₂,E,y,_,_,_,_,hR,hO⟩ := pilot_exact_middle_chart
  let p : RawVar 593 66 → ℂ := fun x => y x.1 x.2
  let F := literalHeadQuotient E₂ (head0 y)
  have h0 : P0.map (eval p)=head0 y := by
    ext i k; change eval p (rawPoly (lab roster 0 i) k)=_
    simp only [rawPoly,eval_X]; rfl
  have hF : (polyHead (b:=66) E₂ P0).map (eval p)=F := by rw [eval_polyHead,h0]
  have hv (j : J9) : vecMul (fun i => eval p (polyMiddle9 E₁ E j i)) F = axis (seatAxis j) := by
    rw [eval_polyMiddle9 y E₁ E j]
    rcases j with j|j
    · exact hR j
    · exact hO j
  have hm : (nestedMatrix9 E₁ E₂ E).map (eval p)=1 := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply,nestedMatrix9]
    let u : Fin 66 → P := polyMiddle9 E₁ E (seatAxis.symm j)
    let G : Matrix (Fin 66) (Fin 27) P := polyHead (b:=66) (s:=39) E₂ P0
    have he : eval p (vecMul u G i) =
        vecMul (eval p ∘ u) (G.map (eval p)) i :=
      congrFun (map_vecMul_cleared (I:=Fin 66) (J:=Fin 27) (eval p) u G) i
    have hv' : vecMul (eval p ∘ u) (G.map (eval p)) = axis j := by
      change vecMul (fun i => eval p (polyMiddle9 E₁ E (seatAxis.symm j) i))
        ((polyHead (b:=66) E₂ P0).map (eval p)) = _
      rw [hF,hv,seatAxis.apply_symm_apply]
    calc
      _ = _ := he
      _ = axis j i := congrFun hv' i
      _ = _ := by simp [axis,Matrix.one_apply,eq_comm]
  exact ⟨E₁,E₂,E,p,by rw [hm]; intro x; exact ⟨x,Matrix.one_mulVec x⟩⟩

#print axioms nested9_local_matrix
end
end RectangularH3.SmallWide.Split162.Pilot
