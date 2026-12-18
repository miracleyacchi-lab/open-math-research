import SplitOwner13Raw164
import SplitPilotNestedPoly162

namespace RectangularH3.SmallWide.Split164
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split160.Pilot09 RectangularH3.SmallWide.Split161.Pilot09
noncomputable section
open RectangularH3.SmallWide.Split162.Pilot
def polyMiddle13 (h : Fin 6) (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) :
    Rows13 h → Fin 66 → P
  | .inl (.inl j) => P13 (unit13 h j)
  | .inl (.inr j) => vecMul
      (fun i : Fin 40 => if i.val < 15 then donorFrame E (P13*polyHead (b:=66) E₁ P14) (survival13 h j) i else 0)
      P13
  | .inr j => rawPoly (mark13 h j)

def nestedMatrix13 (h : Fin 6) (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E₂ : Fin 39 ⊕ Fin 27 ≃ Fin 66)
    (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) : Matrix (Fin 27) (Fin 27) P := fun i j =>
  vecMul (polyMiddle13 h E₁ E ((axes13 h).symm j)) (polyHead (b:=66) E₂ P0) i

theorem eval_polyMiddle13 (h : Fin 6) (y : ListOf 593 66)
    (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) (j : Rows13 h) :
    (fun i => eval (fun x => y x.1 x.2) (polyMiddle13 h E₁ E j i)) =
      match j with
      | .inl u => vecMul (coeff13 h E (owner13 y * literalHeadQuotient E₁ (head14 y)) u) (owner13 y)
      | .inr u => y (mark13 h u) := by
  let p : RawVar 593 66 → ℂ := fun x => y x.1 x.2
  have h13 : P13.map (eval p)=owner13 y := by
    ext i k; change eval p (rawPoly (lab roster donor i) k)=_
    simp only [rawPoly,eval_X]; rfl
  have h14 : P14.map (eval p)=head14 y := by
    ext i k; change eval p (rawPoly (lab roster (next donor) i) k)=_
    simp only [rawPoly,eval_X]; rfl
  rcases j with (j|j)|j
  · funext i
    change eval p (rawPoly (lab roster donor (unit13 h j)) i) =
      vecMul (Pi.single (unit13 h j) 1) (owner13 y) i
    rw [Matrix.single_one_vecMul]
    simp only [rawPoly,eval_X]; rfl
  · let B := P13*polyHead (b:=66) E₁ P14
    change eval p ∘ (vecMul
      (fun i : Fin 40 => if i.val < 15 then donorFrame E B (survival13 h j) i else 0) P13) =
      vecMul (coreMask 15 (donorFrame E (owner13 y*literalHeadQuotient E₁ (head14 y)) (survival13 h j))) (owner13 y)
    rw [map_vecMul_cleared,h13]
    have hB : B.map (eval p)=owner13 y*literalHeadQuotient E₁ (head14 y) := by
      unfold B
      rw [Matrix.map_mul,eval_polyHead,h13,h14]
    have he : (donorFrame E B).map (eval p) =
        donorFrame E (owner13 y*literalHeadQuotient E₁ (head14 y)) := by
      rw [map_donorFrame,hB]
    congr 1
    funext i
    change eval p (if i.val < 15 then donorFrame E B (survival13 h j) i else 0) = _
    by_cases hi : i.val<15
    · rw [if_pos hi]
      have hh := congrFun (congrFun he (survival13 h j)) i
      exact hh.trans (by simp [coreMask,hi])
    · rw [if_neg hi,map_zero]
      simp [coreMask,hi]
  · funext i
    change eval p (rawPoly (mark13 h j) i) = y (mark13 h j) i
    simp only [rawPoly,eval_X]; rfl

set_option maxRecDepth 5000 in
theorem six_local_matrices13 :
    ∃ (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E₂ : Fin 39 ⊕ Fin 27 ≃ Fin 66) (E : Fin 26 ⊕ Fin 14 ≃ Fin 40),
      (∀ j, outPart E₂ j=right27 j) ∧ ∀ h : Fin 6, ∃ p : RawVar 593 66 → ℂ,
      Function.Surjective ((nestedMatrix13 h E₁ E₂ E).map (eval p)).mulVec := by
  obtain ⟨E₁,E₂,E,h₂,_,hy⟩ := raw_family13
  refine ⟨E₁,E₂,E,h₂,fun h => ?_⟩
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

#print axioms six_local_matrices13
end
end RectangularH3.SmallWide.Split164
