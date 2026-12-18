import SplitPilotNested2527_164

namespace RectangularH3.SmallWide.Split164.Pilot2527
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split161
noncomputable section

abbrev P := MvPolynomial (RawVar 593 66) ℂ

def P12 : Matrix (Fin 39) (Fin 66) P := markRows (lab roster 12)
def P13 : Matrix (Fin 40) (Fin 66) P := markRows (lab roster 13)
def P0 : Matrix (Fin 39) (Fin 66) P := markRows (lab roster 0)

def polyMiddle (t : Fin 3) (D : RecFrame) (E : DonorFrame) :
    Rows t ⊕ Plain → Fin 66 → P
  | .inl (.inl j) => P12 (units t j)
  | .inl (.inr j) => vecMul
      (fun i : Fin 39 =>
        if i.val<14 then donorFrame E (P12*polyHead (b:=66) (succFrame D) P13) (survivors t j) i else 0)
      P12
  | .inr (.inl j) => rawPoly (completion t j)
  | .inr (.inr j) => P13 (succRow j)

def nestedMatrix (t : Fin 3) (D : RecFrame) (E : DonorFrame) :
    Matrix (Fin 27) (Fin 27) P := fun i j =>
  vecMul (polyMiddle t D E ((seats t).symm j)) (polyHead (b:=66) D P0) i

theorem eval_polyMiddle (y : ListOf 593 66) (t : Fin 3)
    (D : RecFrame) (E : DonorFrame) (j : Rows t ⊕ Plain) :
    (fun i => eval (fun x => y x.1 x.2) (polyMiddle t D E j i)) =
      match j with
      | .inl u => vecMul (coeff t E (owner12 y * literalHeadQuotient (succFrame D) (owner13 y)) u) (owner12 y)
      | .inr (.inl u) => y (completion t u)
      | .inr (.inr u) => owner13 y (succRow u) := by
  let p : RawVar 593 66 → ℂ := fun x => y x.1 x.2
  have h12 : P12.map (eval p)=owner12 y := by
    ext i k; change eval p (rawPoly (lab roster 12 i) k)=_
    simp only [rawPoly,eval_X]; rfl
  have h13 : P13.map (eval p)=owner13 y := by
    ext i k; change eval p (rawPoly (lab roster 13 i) k)=_
    simp only [rawPoly,eval_X]; rfl
  rcases j with (j|j)|(j|j)
  · funext i
    change eval p (rawPoly (lab roster 12 (units t j)) i) =
      vecMul (Pi.single (units t j) 1) (owner12 y) i
    rw [Matrix.single_one_vecMul]
    simp only [rawPoly,eval_X]; rfl
  · let B := P12*polyHead (b:=66) (succFrame D) P13
    change eval p ∘ (vecMul
      (fun i : Fin 39 => if i.val < 14 then donorFrame E B (survivors t j) i else 0) P12) =
      vecMul (coreMask 14 (donorFrame E
        (owner12 y*literalHeadQuotient (succFrame D) (owner13 y)) (survivors t j))) (owner12 y)
    rw [map_vecMul_cleared,h12]
    have hB : B.map (eval p)=owner12 y*literalHeadQuotient (succFrame D) (owner13 y) := by
      unfold B
      rw [Matrix.map_mul,eval_polyHead,h12,h13]
    have he : (donorFrame E B).map (eval p) =
        donorFrame E (owner12 y*literalHeadQuotient (succFrame D) (owner13 y)) := by
      rw [map_donorFrame,hB]
    congr 1
    funext i
    change eval p (if i.val<14 then donorFrame E B (survivors t j) i else 0) = _
    by_cases hi : i.val<14
    · rw [if_pos hi]
      have hh := congrFun (congrFun he (survivors t j)) i
      exact hh.trans (by simp [coreMask,hi])
    · rw [if_neg hi,map_zero]
      simp [coreMask,hi]
  · funext i
    change eval p (rawPoly (completion t j) i)=_
    simp only [rawPoly,eval_X]; rfl
  · exact congrFun h13 (succRow j)

set_option maxRecDepth 5000 in
theorem nested_2527_local_matrices (D : RecFrame) :
    ∃ E : DonorFrame, (∀ j, outPart E j=fixed j) ∧
      ∀ t : Fin 3, ∃ p : RawVar 593 66 → ℂ, (nestedMatrix t D E).map (eval p)=1 := by
  obtain ⟨E,hE,hy⟩ := exact_2527_charts D
  refine ⟨E,hE,fun t => ?_⟩
  obtain ⟨y,_,_,_,hR,hO,hU⟩ := hy t
  let p : RawVar 593 66 → ℂ := fun x => y x.1 x.2
  let F := literalHeadQuotient D (owner0 y)
  have h0 : P0.map (eval p)=owner0 y := by
    ext i k; change eval p (rawPoly (lab roster 0 i) k)=_
    simp only [rawPoly,eval_X]; rfl
  have hF : (polyHead (b:=66) D P0).map (eval p)=F := by rw [eval_polyHead,h0]
  have hv (j : Rows t ⊕ Plain) : vecMul (fun i => eval p (polyMiddle t D E j i)) F = axis (seats t j) := by
    rw [eval_polyMiddle y t D E j]
    rcases j with j|(j|j)
    · exact hR j
    · exact hO j
    · exact hU j
  refine ⟨p,Matrix.ext fun i j => ?_⟩
  simp only [Matrix.map_apply,nestedMatrix]
  let u : Fin 66 → P := polyMiddle t D E ((seats t).symm j)
  let G : Matrix (Fin 66) (Fin 27) P := polyHead (b:=66) (s:=39) D P0
  have he : eval p (vecMul u G i) =
      vecMul (eval p ∘ u) (G.map (eval p)) i :=
    congrFun (map_vecMul_cleared (I:=Fin 66) (J:=Fin 27) (eval p) u G) i
  have hv' : vecMul (eval p ∘ u) (G.map (eval p)) = axis j := by
    change vecMul (fun i => eval p (polyMiddle t D E ((seats t).symm j) i))
      ((polyHead (b:=66) D P0).map (eval p)) = _
    rw [hF,hv,Equiv.apply_symm_apply]
  calc
    _ = _ := he
    _ = _ := congrFun hv' i
    _ = _ := by simp [axis,Matrix.one_apply,eq_comm]

#print axioms eval_polyMiddle
#print axioms nested_2527_local_matrices
end
end RectangularH3.SmallWide.Split164.Pilot2527
