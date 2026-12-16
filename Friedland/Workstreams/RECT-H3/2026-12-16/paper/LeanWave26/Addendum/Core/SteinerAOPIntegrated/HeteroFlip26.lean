import HeteroReindex26

namespace RectangularH3.ShortPencil.Hetero
open MvPolynomial
noncomputable section

variable {I J O W : Type*} {r : ℕ}

abbrev flipCol : Col I J W O r ≃ Col J I W O r :=
  Equiv.sumCongr (Equiv.prodCongr (.refl O) (Equiv.sumComm I J)) (.refl (Fin r × W))

def flipRow : Row I J W ≃ Row J I W where
  toFun u := (u.2.1,u.1,u.2.2)
  invFun u := (u.2.1,u.1,u.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def flipParameters (p : Var I J r → ℂ) : Var J I r → ℂ :=
  fun (k,u) => p (k,Equiv.sumComm J I u)

variable [DecidableEq I] [DecidableEq J] [DecidableEq W]

theorem matrix_flip (q : O ↪ Fin r) (z : O → W → ℂ) (p : Var I J r → ℂ)
    (i : Row I J W) (j : Col I J W O r) :
    ((matrix q z).map (eval p)) i j =
      ((matrix q z).map (eval (flipParameters p))) (flipRow i) (flipCol j) := by
  obtain ⟨u,v,w⟩ := i
  rcases j with (⟨x,y|y⟩|⟨x,l⟩)
  · by_cases h : u=y <;> simp [matrix,flipRow,flipParameters,h]
  · by_cases h : v=y <;> simp [matrix,flipRow,flipParameters,h]
  · by_cases h : w=l <;> simp [matrix,flipRow,flipParameters,h,mul_comm]

variable [Fintype I] [Fintype J] [Fintype O] [Fintype W]

theorem flip_local (q : O ↪ Fin r) (z : O → W → ℂ)
    (h : ∃ p : Var I J r → ℂ, Function.Surjective ((matrix q z).map (eval p)).mulVec) :
    ∃ p : Var J I r → ℂ, Function.Surjective ((matrix q z).map (eval p)).mulVec := by
  obtain ⟨p,hp⟩ := h
  let μ := flipRow (I:=I) (J:=J) (W:=W)
  let ν := flipCol (I:=I) (J:=J) (W:=W) (O:=O) (r:=r)
  refine ⟨flipParameters p,?_⟩
  intro y
  obtain ⟨x,hx⟩ := hp (y ∘ μ)
  refine ⟨x ∘ ν.symm,?_⟩
  funext j
  obtain ⟨i,rfl⟩ := μ.surjective j
  have hxi := congrFun hx i
  change _ = y (μ i)
  change _ = y (μ i) at hxi
  rw [←hxi]
  simp only [Matrix.mulVec_apply,dotProduct]
  apply (Fintype.sum_equiv ν _ _ ?_).symm
  intro k
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  exact congrArg (fun w : ℂ => w * x k) (matrix_flip q z p i k)

#print axioms flip_local
end
end RectangularH3.ShortPencil.Hetero
