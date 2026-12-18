import SplitReceiver39Span164

namespace RectangularH3.SmallWide.Split164
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split162.Pilot
open RectangularH3.SmallWide.Split161.Pilot09
open RectangularH3.SmallWide.Split158.Pilot
noncomputable section
open RectangularH3.SmallWide.Split160.Pilot09 in
set_option maxRecDepth 5000 in
theorem six_local_aligned13 :
    ∃ (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E₂ : Fin 39 ⊕ Fin 27 ≃ Fin 66) (E : Fin 26 ⊕ Fin 14 ≃ Fin 40),
      (∀ j, outPart E₂ j=right27 j) ∧ (∀ j, outPart E j=fixed j) ∧ ∀ h : Fin 6, ∃ p : RawVar 593 66 → ℂ,
      Function.Surjective ((nestedMatrix13 h E₁ E₂ E).map (eval p)).mulVec := by
  obtain ⟨E₁,E₂,E,h₂,hE,hy⟩ := raw_family13
  refine ⟨E₁,E₂,E,h₂,hE,fun h => ?_⟩
  obtain ⟨y,_,_,_,hR,hO⟩ := hy h
  let p : RawVar 593 66 → ℂ := fun x => y x.1 x.2
  let F := literalHeadQuotient E₂ (head0 y)
  have h0 : P0.map (eval p)=head0 y := by
    ext i k; change eval p (rawPoly (lab roster 0 i) k)=_
    simp only [rawPoly,eval_X]; rfl
  have hF : (polyHead (b:=66) E₂ P0).map (eval p)=F := by rw [eval_polyHead,h0]
  have hv (j : Rows13 h) : vecMul (fun i => eval p (polyMiddle13 h E₁ E j i)) F = axis (axes13 h j) := by
    rw [eval_polyMiddle13 h y E₁ E j]
    rcases j with j|j
    · exact hR j
    · exact hO j
  have hm : (nestedMatrix13 h E₁ E₂ E).map (eval p)=1 := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply,nestedMatrix13]
    let u : Fin 66 → P := polyMiddle13 h E₁ E ((axes13 h).symm j)
    let G : Matrix (Fin 66) (Fin 27) P := polyHead (b:=66) (s:=39) E₂ P0
    have he : eval p (vecMul u G i) =
        vecMul (eval p ∘ u) (G.map (eval p)) i :=
      congrFun (map_vecMul_cleared (I:=Fin 66) (J:=Fin 27) (eval p) u G) i
    have hv' : vecMul (eval p ∘ u) (G.map (eval p)) = axis j := by
      change vecMul (fun i => eval p (polyMiddle13 h E₁ E ((axes13 h).symm j) i))
        ((polyHead (b:=66) E₂ P0).map (eval p)) = _
      rw [hF,hv,Equiv.apply_symm_apply]
    calc
      _ = _ := he
      _ = axis j i := congrFun hv' i
      _ = _ := by simp [axis,Matrix.one_apply,eq_comm]
  exact ⟨p,by rw [hm]; intro x; exact ⟨x,Matrix.one_mulVec x⟩⟩

open RectangularH3.SmallWide.Split164.Pilot2527 in
/-- Receiver 0: all 39 fixed middle matrices have full rank at one tuple,
with all chosen frame indices fixed and any prescribed nonzero gate. -/
theorem receiver39_aligned_middle :
    ∃ (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E₂ : RecFrame) (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) (D : DonorFrame),
      (∀ j, outPart E j=Split160.Pilot09.fixed j) ∧ (∀ j, outPart D j=Pilot2527.fixed j) ∧ ∀ den : RectangularH3.SmallWide.Split162.Pilot.P, den ≠ 0 →
      ∃ p : RawVar 593 66 → ℂ, eval p den ≠ 0 ∧
        ∀ j, Function.Surjective (((receiver39 E₁ E₂ E D j).map (eval p)).mulVec) := by
  obtain ⟨E₁,E₂,E,_,hE,h⟩ := six_local_aligned13
  obtain ⟨D,hFix,hD⟩ := nested_2527_local_matrices E₂
  refine ⟨E₁,E₂,E,D,hE,hFix,fun den hd => normalized_common_receiver_open (receiver39 E₁ E₂ E D) ?_ hd⟩
  intro s
  rcases s with j|(t|i)
  · exact h j
  · obtain ⟨p,hp⟩ := hD t
    refine ⟨p,?_⟩
    change Function.Surjective ((nestedMatrix t E₂ D).map (eval p)).mulVec
    rw [hp]
    exact fun x => ⟨x,Matrix.one_mulVec x⟩
  · obtain ⟨q,hh⟩ := unit30_local i E₂
    refine ⟨q,?_⟩
    change Function.Surjective ⇑(((unitMatrix E₂ i).map (eval q)).mulVecLin)
    apply LinearMap.range_eq_top.mp
    rw [Matrix.range_mulVecLin, show ((unitMatrix E₂ i).map (eval q)).col = _ from funext (unitMatrix_col E₂ i q)]
    exact hh


#print axioms receiver39_aligned_middle
end
end RectangularH3.SmallWide.Split164
