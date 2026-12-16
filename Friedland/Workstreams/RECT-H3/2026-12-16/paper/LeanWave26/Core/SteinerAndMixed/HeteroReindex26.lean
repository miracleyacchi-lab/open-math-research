import PencilHeteroGlue

namespace RectangularH3.ShortPencil.Hetero
open MvPolynomial
noncomputable section

variable {I J I' J' O W : Type*} {r : ℕ}
variable [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [Fintype O] [Fintype W]
variable [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J'] [DecidableEq W]

abbrev colEquiv (A : I ≃ I') (B : J ≃ J') :
    Col I J W O r ≃ Col I' J' W O r :=
  Equiv.sumCongr (Equiv.prodCongr (.refl O) (Equiv.sumCongr A B)) (.refl (Fin r × W))

abbrev rowEquiv (A : I ≃ I') (B : J ≃ J') : Row I J W ≃ Row I' J' W :=
  Equiv.prodCongr A (Equiv.prodCongr B (.refl W))

def pullParameters (A : I ≃ I') (B : J ≃ J') (p : Var I J r → ℂ) :
    Var I' J' r → ℂ :=
  fun (k,u) => p (k,(Equiv.sumCongr A.symm B.symm) u)

omit [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [Fintype O] [Fintype W] in
theorem matrix_reindex (A : I ≃ I') (B : J ≃ J')
    (q : O ↪ Fin r) (z : O → W → ℂ) (p : Var I J r → ℂ)
    (i : Row I J W) (j : Col I J W O r) :
    ((matrix q z).map (eval p)) i j =
      ((matrix q z).map (eval (pullParameters A B p))) (rowEquiv A B i) (colEquiv A B j) := by
  obtain ⟨u,v,w⟩ := i
  rcases j with (⟨x,y|y⟩|⟨x,l⟩)
  · by_cases h : u=y <;> simp [matrix,pullParameters,A.injective.eq_iff,h]
  · by_cases h : v=y <;> simp [matrix,pullParameters,B.injective.eq_iff,h]
  · by_cases h : w=l <;> simp [matrix,pullParameters,h]

/-- Maps the witness of local rank to common axis types without changing
labels, owners, parameters viewed on their correct coordinates, or ranks. -/
theorem reindex_local (A : I ≃ I') (B : J ≃ J')
    (q : O ↪ Fin r) (z : O → W → ℂ)
    (h : ∃ p : Var I J r → ℂ, Function.Surjective ((matrix q z).map (eval p)).mulVec) :
    ∃ p : Var I' J' r → ℂ, Function.Surjective ((matrix q z).map (eval p)).mulVec := by
  obtain ⟨p,hp⟩ := h
  let μ := rowEquiv (W:=W) A B
  let ν := colEquiv (W:=W) (O:=O) (r:=r) A B
  refine ⟨pullParameters A B p,?_⟩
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
  exact congrArg (fun w : ℂ => w * x k) (matrix_reindex A B q z p i k)

#print axioms reindex_local
end
end RectangularH3.ShortPencil.Hetero
