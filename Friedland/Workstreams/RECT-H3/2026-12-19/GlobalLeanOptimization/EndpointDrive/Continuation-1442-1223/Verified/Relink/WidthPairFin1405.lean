import WidthPairBlockWitness1405
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

/-- Rename the B-coordinate only. This changes neither the old-edge
nor the new-centre labels, and keeps the actual sec ratio. -/
def rawBReindex1405 {E A B B' C : Type*} (p : B≃B') :
    WidthRaw E A B C→WidthRaw E A B' C
  | .inl (e,b)=>.inl (e,p b)
  | .inr (.inl (e,c))=>.inr (.inl (e,c))
  | .inr (.inr (.inl (i,b)))=>.inr (.inr (.inl (i,p b)))
  | .inr (.inr (.inr (i,c)))=>.inr (.inr (.inr (i,c)))

def rowBReindex1405 {B B' C : Type*} (p : B≃B') :
    RowIndex B C≃RowIndex B' C := Equiv.sumCongr p (Equiv.refl _)

theorem active_row_reindex1405 {E A B B' C : Type*} [DecidableEq A]
    (inc : A→E→Prop) [DecidableRel inc] (s : A→ℂ) (i : A)
    (p : B≃B') (v : WidthRaw E A B' C→ℂ) :
    ((activeRowMatrix1338 inc s i).map (eval (v ∘ rawBReindex1405 p)))=
      ((activeRowMatrix1338 inc s i).map (eval v)).submatrix (rowBReindex1405 p) id := by
  ext a j
  rcases a with b|c|x <;> rcases j with e|e|j <;>
    simp [activeRowMatrix1338,rowMatrix1140,Matrix.map_apply,Matrix.submatrix_apply,
      rowBReindex1405,activeRowEmbed1338,rawBReindex1405,Subtype.property]

theorem sec_derivative_reindex1405 {E A B B' C : Type*}
    [DecidableEq E] [DecidableEq A] (f g : E→A) (s : A→ℂ) (i l : A) (sec : E)
    (p : B≃B') (v : WidthRaw E A B' C→ℂ) :
    ((secDerivative1405 f g s i l sec).map (eval (v ∘ rawBReindex1405 p)))=
      ((secDerivative1405 f g s i l sec).map (eval v)).submatrix (rowBReindex1405 p) id := by
  ext a j
  rcases a with b|c|x <;> rcases j with e|e|j <;>
    simp [secDerivative1405,Matrix.map_apply,Matrix.submatrix_apply,
      rowBReindex1405]
  all_goals split <;> simp [*,rawBReindex1405]

theorem pair_block_reindex1405 {E A B B' C : Type*}
    [DecidableEq E] [DecidableEq A] (f g : E→A) (s : A→ℂ) (i l : A) (sec : E)
    (p : B≃B') (v : WidthRaw E A B' C→ℂ) :
    ((secPairBlock1405 f g s i l sec).map (eval (v ∘ rawBReindex1405 p)))=
      ((secPairBlock1405 f g s i l sec).map (eval v)).submatrix
        (Equiv.sumCongr (rowBReindex1405 p) (rowBReindex1405 p)) id := by
  ext a j
  rcases a with a|a <;> rcases j with j|j
  · exact congrFun (congrFun (active_row_reindex1405 (edgeInc1405 f g) s i p v) a) j
  · simp [secPairBlock1405,Matrix.fromBlocks,Matrix.map_apply]
  · exact congrFun (congrFun (sec_derivative_reindex1405 f g s i l sec p v) a) j
  · exact congrFun (congrFun (active_row_reindex1405 (edgeInc1405 f g) s l p v) a) j

theorem row_reindex_surj1405 {I I' J : Type*} [Fintype J] (p : I≃I')
    (M : Matrix I' J ℂ) (h : Function.Surjective M.mulVec) :
    Function.Surjective (M.submatrix p id).mulVec := by
  intro y
  obtain ⟨u,hu⟩ := h (y ∘ p.symm)
  refine ⟨u,?_⟩
  funext i
  have hh := congrFun hu (p i)
  change (∑ j,M (p i) j*u j)=y i
  simpa [Matrix.mulVec,dotProduct] using hh

/-- The genuine pair witness at Fin b, without assuming the old S
configuration in constructing it. -/
theorem pair_block_witness_fin1405 {a b c r k : ℕ}
    (f g : Fin r→Fin a) (hfg : ∀ e,f e≠g e)
    (s : Fin a→ℂ) (hs : Function.Injective s)
    (i l : Fin a) (sec : Fin r)
    (hi : edgeInc1405 f g i sec) (hl : ¬edgeInc1405 f g l sec)
    (hNo : ∀ e, ¬(edgeInc1405 f g i e ∧ edgeInc1405 f g l e))
    (hBC : b≤c) (hkB : k+1≤b) (hSpan : b+1≤2*k) (hSum : b+c-2*k=a-1)
    (hdH : Fintype.card {e // edgeInc1405 f g i e}=k+1)
    (hdL : Fintype.card {e // edgeInc1405 f g l e}=k) :
    ∃ v : WidthRaw (Fin r) (Fin a) (Fin b) (Fin c)→ℂ,
      Function.Surjective ((secPairBlock1405 f g s i l sec).map (eval v)).mulVec := by
  let B0:=Fin (b-1)
  let p : Fin b≃Unit⊕B0 := (finCongr (by omega : b=1+(b-1))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr finOneEquiv (Equiv.refl B0)))
  obtain ⟨v,hv⟩:=pair_block_witness1405 (B:=B0) f g hfg s hs i l sec hi hl hNo
    (Fintype.card_fin a) (Fintype.card_congr p |>.symm.trans (Fintype.card_fin b))
    (Fintype.card_fin c) hBC hkB hSpan hSum hdH hdL
  refine ⟨v ∘ rawBReindex1405 p,?_⟩
  rw [pair_block_reindex1405]
  exact row_reindex_surj1405 _ _ hv

#print axioms active_row_reindex1405
#print axioms sec_derivative_reindex1405
#print axioms pair_block_reindex1405
#print axioms row_reindex_surj1405
#print axioms pair_block_witness_fin1405
end RectangularH3.WidthStep
