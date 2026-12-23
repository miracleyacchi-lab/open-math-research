import WidthQuotientActual1140
import WidthRowCard1140
import WidthGlueExit1140
namespace RectangularH3.WidthStep
open RectangularH3 Matrix MvPolynomial
open scoped BigOperators
/-- V24 §5.1–5.4 and §5.8, whenever the degree bound supplies the
a-2 residual directions at every row. Old S is not assumed at the edge
specialization: the two determinants are multiplied on the full raw. -/
theorem grid_step_of_edges1140 {a b c r : ℕ}
    (old : GridSpan a b c r)
    (f g : Fin r→Fin a) (hfg : ∀ e,f e≠g e)
    (hD : ∀ i : Fin a,
      b-Fintype.card {e // i=f e∨i=g e} +
      (c-Fintype.card {e // i=f e∨i=g e})+1 ≤ a-1) :
    GridSpan a (b+2) (c+2) (r+a) := by
  classical
  let s (i : Fin a) : ℂ := i.val
  have hs : Function.Injective s := fun i j h=>Fin.ext (Nat.cast_injective h)
  have hRow (i : Fin a) :
      ∃ v : WidthRaw (Fin r) (Fin a) (Fin b) (Fin c)→ℂ,
        Function.Surjective ((rowMatrix1140 (fun i e=>i=f e∨i=g e) s i).map (eval v)).mulVec := by
    apply row_surj_of_card1140 hs i
    simpa only [Fintype.card_fin] using hD i
  obtain ⟨v,hv⟩ := common_surjective1140 _ hRow
  have hQ := quotient_actual_of_rows1140 f g hfg s hs v hv
  exact grid_step_of_quotient1140 old s ⟨fromEdges1140 f g v,hQ⟩

#print axioms grid_step_of_edges1140
end RectangularH3.WidthStep
