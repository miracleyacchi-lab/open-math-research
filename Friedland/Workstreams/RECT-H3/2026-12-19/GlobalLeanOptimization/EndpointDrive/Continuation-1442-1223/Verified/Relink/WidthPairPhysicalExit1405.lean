import WidthSecDerivative1405
import WidthPairBlock1405
import WidthNativeSchedule1338
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

/-- All physical residual conormals annihilate the active row, using
the actual original edge subset. -/
theorem physical_active_residual1405 {E A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f g : E→A) (hfg : ∀ e,f e≠g e) (s : A→ℂ) (hs : Function.Injective s)
    (v : WidthRaw E A B C→ℂ) (q : NewTen A B C→ℂ)
    (hq : (quotientAt1302 s (fromEdges1140 f g v))ᵀ.mulVec q=0) (i : A) :
    (physicalRow1338 q i) ᵥ* ((activeRowMatrix1338 (edgeInc1405 f g) s i).map (eval v))=0 := by
  have h := physical_residual_tests1338 f g hfg s hs v q hq i
  funext j
  exact congrFun h (activeRowEmbed1338 j)

/-- The real old first-factor perturbation uses every secured edge
exactly at its low partner and nowhere else. -/
noncomputable def scheduleShift1405 {a r ell : ℕ} (L : Fin ell↪Fin a) (sec : Fin ell↪Fin r) :
    Fin r→Fin a→ℂ :=
  fun e i=>∑ j:Fin ell, if e=sec j ∧ i=L j then 1 else 0

theorem scheduleShift_read1405 {a r ell : ℕ} (f g : Fin r→Fin a)
    (H L : Fin ell↪Fin a) (sec : Fin ell↪Fin r)
    (hOther : ∀ j j',j≠j'→¬edgeInc1405 f g (H j') (sec j))
    (j : Fin ell) (e : {e//edgeInc1405 f g (H j) e}) (i : Fin a) :
    scheduleShift1405 L sec e.val i=
      if e.val=sec j then if i=L j then 1 else 0 else 0 := by
  classical
  unfold scheduleShift1405
  rw [Finset.sum_eq_single j]
  · by_cases h1 : e.val=sec j <;> by_cases h2 : i=L j <;> simp [h1,h2]
  · intro j' _ hj'
    have h : e.val≠sec j' := fun he=>hOther j' j hj' (he ▸ e.property)
    simp [h]
  · simp

/-- Actual physical exit from the simultaneous polynomial two-row
tests, using one genuine perturbation of the original old first factors.
There is no independently posited kernel-to-cokernel map in this type. -/
theorem grid_step_of_pair_blocks1405 {a b c r ell : ℕ}
    (old : GridSpan a b c r)
    (f g : Fin r→Fin a) (hfg : ∀ e,f e≠g e)
    (H L : Fin ell↪Fin a) (sec : Fin ell↪Fin r)
    (_hSec : ∀ j,edgeInc1405 f g (H j) (sec j))
    (hOther : ∀ j j',j≠j'→¬edgeInc1405 f g (H j') (sec j))
    (s : Fin a→ℂ) (hs : Function.Injective s)
    (v : WidthRaw (Fin r) (Fin a) (Fin b) (Fin c)→ℂ)
    (hHigh : ∀ i, (∀ j,i≠L j)→Function.Surjective
       ((activeRowMatrix1338 (edgeInc1405 f g) s i).map (eval v)).mulVec)
    (hPairs : ∀ j,Function.Surjective
       ((secPairBlock1405 f g s (H j) (L j) (sec j)).map (eval v)).mulVec) :
    GridSpan a (b+2) (c+2) (r+a) := by
  classical
  let w:=fromEdges1140 f g v
  let d:=scheduleShift1405 L sec
  let M:=quotientAt1302 s w
  let N:=quotientAt1302 s (shiftRaw1302 w d 1)-M
  let R (i : Fin a) := (activeRowMatrix1338 (edgeInc1405 f g) s i :
      Matrix (RowIndex (Fin b) (Fin c)) _ (MvPolynomial _ ℂ)).map (eval v)
  let D (j : Fin ell) := (secDerivative1405 f g s (H j) (L j) (sec j) :
      Matrix (RowIndex (Fin b) (Fin c)) _ (MvPolynomial _ ℂ)).map (eval v)
  let A := RowIndex (Fin b) (Fin c)
  have hP (j : Fin ell) : Function.Surjective (Matrix.fromBlocks (R (H j)) 0 (D j) (R (L j))).mulVec := by
    have hM : (secPairBlock1405 f g s (H j) (L j) (sec j)).map (eval v)=
        Matrix.fromBlocks (R (H j)) 0 (D j) (R (L j)) := by
      exact sec_pair_block_eval1405 f g s (H j) (L j) (sec j) v
    simpa only [hM] using hPairs j
  have hPre (j : Fin ell) (a : A) :
      ∃ u : ActiveRowCol1338 (edgeInc1405 f g) (H j)→ℂ,
      ∃ v0 : ActiveRowCol1338 (edgeInc1405 f g) (L j)→ℂ,
        (R (H j)).mulVec u=0 ∧ (D j).mulVec u+(R (L j)).mulVec v0=Pi.single a 1 :=
    pair_block_preimages1405 _ _ _ (hP j) (Pi.single a 1)
  choose u v0 hu hv using hPre
  have hLift (j : Fin ell) (x : A) :
      ∃ z : AllArms (Fin r) (Fin a) (Fin b) (Fin c)→ℂ,M.mulVec z=0 ∧
        N.mulVec z=N.mulVec ((rowVelocity1405 f g s (H j)).mulVec (u j x)) :=
    row_kernel_physical_lift1405 f g hfg s hs v (H j) (u j x) (hu j x) d
  choose z hz hn using hLift
  let V : Matrix (AllArms (Fin r) (Fin a) (Fin b) (Fin c)) (Fin ell×A) ℂ :=
    fun i j=>z j.1 j.2 i
  have hK : M*V=0 := by
    ext k ⟨j,a⟩
    exact congrFun (hz j a) k
  apply grid_step_firstorder_dual1302 old s w d V hK
  intro q hq hSep
  have hq' : Mᵀ.mulVec q=0 := hq
  have hR (i : Fin a) : (physicalRow1338 q i) ᵥ* R i=0 :=
    physical_active_residual1405 f g hfg s hs v q hq i
  have hTest (j : Fin ell) (a : A) : dotProduct (physicalRow1338 q (L j)) ((D j).mulVec (u j a))=0 := by
    have h0 : dotProduct q (N.mulVec (z j a))=0 := by
      have h := congrFun hSep (j,a)
      change ((N*V)ᵀ).mulVec q (j,a)=0 at h
      rw [Matrix.transpose_mul,←Matrix.mulVec_mulVec] at h
      change dotProduct (V.col (j,a)) (Nᵀ.mulVec q)=0 at h
      rw [dotProduct_comm,Matrix.mulVec_transpose,←Matrix.dotProduct_mulVec] at h
      exact h
    have hRead :
        (N*rowVelocity1405 f g s (H j))ᵀ.mulVec q=(D j)ᵀ.mulVec (physicalRow1338 q (L j)) :=
      sec_derivative_read1405 f g s (H j) (L j) (sec j) v d
        (scheduleShift_read1405 f g H L sec hOther j) q hq
    have h := hn j a
    rw [h,Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,hRead,
      Matrix.mulVec_transpose,←Matrix.dotProduct_mulVec] at h0
    exact h0
  have hAll (i : Fin a) : physicalRow1338 q i=0 := by
    by_cases h : ∃ j,i=L j
    · obtain ⟨j,rfl⟩:=h
      funext a
      have hh := congrArg (dotProduct (physicalRow1338 q (L j))) (hv j a)
      rw [dotProduct_add,hTest,Matrix.dotProduct_mulVec,hR,zero_dotProduct,
        zero_add,dotProduct_single_one] at hh
      exact hh.symm
    · have hN : ∀ j,i≠L j := fun j hj=>h ⟨j,hj⟩
      exact vecMul_zero_of_surj1140 (R i) (hHigh i hN) _ (hR i)
  exact physical_rows_zero1338 s w q hq hAll
#print axioms physical_active_residual1405
#print axioms scheduleShift_read1405
#print axioms grid_step_of_pair_blocks1405
end RectangularH3.WidthStep
