import ThirdG7SymbolicStackedDiagonal1854
import ThirdG7ActualResidualNondegenerate1732

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I S P Q : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
  {m : ℕ}

/-- A nonzero physical left residual really does provide one admissible
pivot from the finite original right complement. This removes the choice
assumption for the symbolic paired case. -/
theorem g7_choose_actual_symbolic_diagonal
    (d : MvPolynomial (Fin m) K) (z : Fin m → K) (hd : eval z d ≠ 0)
    (A : Matrix S I (Localization.Away d)) (c : S ↪ I) (hA₀ : IsUnit (A.submatrix id c).det)
    (U : Matrix I P K) (V : Matrix Q I K) (p : P → I) (q : Q → I) (r : S → Q ⊕ P)
    (hp : (U.submatrix p id).det ≠ 0) (hq : (Vᵀ.submatrix q id).det ≠ 0) (hVU : V * U = 0)
    (hA : A.map (g7PathEval d z hd) = (g7StackRows Uᵀ q).submatrix r id)
    (hRank : (g7StackRows Uᵀ q).rank = Fintype.card S)
    (hDet : ((g7StackRows Uᵀ q).submatrix r c).det ≠ 0)
    (x : I → Localization.Away d)
    (hx : V *ᵥ (fun i => g7PathEval d z hd (x i)) = 0)
    (hxp : (fun i => g7PathEval d z hd (x i)) ∘ p = 0)
    (hn : (fun i => g7PathEval d z hd (x i)) ≠ 0) :
    ∃ j : {i // i ∉ Set.range c}, g7PathEval d z hd (g7SymbolicStackedTest d A c x j) ≠ 0 := by
  classical
  by_contra! hNo
  apply hn
  let f := g7PathEval d z hd
  let F := f.toRingHom
  let x' : I → K := fun i => f (x i)
  let E := g7ActualStackedLinearChart Uᵀ q r c hRank hDet
  let H : ({i // i ∉ Set.range c} → K) →ₗ[K] K :=
    { toFun := fun w => dotProduct x' (E.symm w).val
      map_add' := by intro a b; rw [map_add]; exact dotProduct_add _ _ _
      map_smul' := by intro a b; rw [map_smul]; exact dotProduct_smul _ _ _ }
  have hz (y' : (g7LiteralStacked Uᵀ q).ker) : A.map f *ᵥ y'.val = 0 := by
    have h0 := (g7_stacked_kernel_readback Uᵀ q _).mp y'.property
    rw [hA]
    funext i
    exact congrFun h0 (r i)
  have h0 : (fun i : S => f ((0 : S → Localization.Away d) i)) = (0 : S → K) :=
    funext fun _ => map_zero f
  have hCoeffs : g7LinearCoeffs H = 0 := by
    funext j
    let y' := E.symm (Pi.single j (1 : K))
    have hcoord (l : {i // i ∉ Set.range c}) :
        (Pi.single j (1 : K) : {i // i ∉ Set.range c} → K) l = y'.val l := by
      change _ = E y' l
      rw [E.apply_symm_apply]
    have hslot (l : {i // i ∉ Set.range c}) :
        f ((Pi.single j (1 : Localization.Away d) : {i // i ∉ Set.range c} → Localization.Away d) l)
          = y'.val l := by
      rw [← hcoord l]
      by_cases h : l = j
      · subst l; simp
      · simp [h]
    have hfill := g7_rational_representative_readback d z hd A c hA₀ 0 (Pi.single j 1)
      y'.val hslot (by
      change A.map f *ᵥ y'.val = (fun i : S => f ((0 : S → Localization.Away d) i))
      rw [h0]; exact hz y')
    have he := hNo j
    change F (dotProduct x (g7RationalRepresentativeFill d A c 0 (Pi.single j 1))) = 0 at he
    rw [RingHom.map_dotProduct] at he
    change dotProduct x' (fun i => f (g7RationalRepresentativeFill d A c 0 (Pi.single j 1) i))
      = 0 at he
    rw [hfill] at he
    change g7LinearCoeffs H j = 0
    rw [g7LinearCoeffs, Pi.basisFun_apply]
    exact he
  apply g7_actual_left_representative_zero U V p q hp hq hVU x' hx hxp
  intro y hy hyq
  let Y : (g7LiteralStacked Uᵀ q).ker :=
    ⟨y,LinearMap.mem_ker.mpr (Prod.ext hyq hy)⟩
  have hh : H (E Y) = 0 := by
    rw [g7_diagonal_in_actual_frame,hCoeffs]
    simp [g7Dot]
  change dotProduct x' (E.symm (E Y)).val = 0 at hh
  rw [E.symm_apply_apply] at hh
  exact hh

#print axioms g7_choose_actual_symbolic_diagonal
end RectangularH3.ThirdG9
