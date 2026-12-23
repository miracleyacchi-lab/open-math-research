import WidthTangentLift1140
import WidthCommonOpen1140
namespace RectangularH3.WidthStep
open RectangularH3 Matrix MvPolynomial
open scoped BigOperators

/-- Independently nonzero old and quotient determinants are selected on
the one full polynomial chart, with their literal row/column types. -/
theorem common_two1140 {V I J K H : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype H]
    (M : Matrix I J (MvPolynomial V ℂ)) (N : Matrix K H (MvPolynomial V ℂ))
    (hM : ∃ x, Function.Surjective (M.map (eval x)).mulVec)
    (hN : ∃ x, Function.Surjective (N.map (eval x)).mulVec) :
    ∃ x, Function.Surjective (M.map (eval x)).mulVec ∧
      Function.Surjective (N.map (eval x)).mulVec := by
  classical
  let R : Bool→Type _ := fun b=>if b then I else K
  let S : Bool→Type _ := fun b=>if b then J else H
  let : (b : Bool) → Fintype (R b) := fun b => by cases b <;> simp [R] <;> infer_instance
  let : (b : Bool) → Fintype (S b) := fun b => by cases b <;> simp [S] <;> infer_instance
  let P (b : Bool) : Matrix (R b) (S b) (MvPolynomial V ℂ) := by
    cases b
    · exact N
    · exact M
  have hP (b : Bool) : ∃ x, Function.Surjective ((P b).map (eval x)).mulVec := by
    cases b
    · exact hN
    · exact hM
  obtain ⟨v,hv⟩ := common_surjective1140 P hP
  exact ⟨v,hv true,hv false⟩

/-- The actual old coordinate variables are supplied by the inductive
GridSpan witness; new variables in that specialization are irrelevant. -/
theorem old_matrix_of_grid1140 {a b c r : ℕ} (h : GridSpan a b c r) :
    ∃ v : FullRaw (Fin r) (Fin a) (Fin b) (Fin c)→ℂ,
      Function.Surjective (oldTangent1140.map (eval v)).mulVec := by
  obtain ⟨x,y,z,hspan⟩ := h
  let v : FullRaw (Fin r) (Fin a) (Fin b) (Fin c)→ℂ := fun q=>match q with
    | .inl (e,i) => (x e i).val
    | .inr (.inl (e,j)) => (y e j).val
    | .inr (.inr (.inl (e,k))) => (z e k).val
    | _ => 0
  refine ⟨v,?_⟩
  rw [oldTangent1140,tangent_map1140]
  intro T
  obtain ⟨u,V,w,hT⟩ := hspan (fun i j k=>T (i,j,k))
  let q : Arms (Fin r) (Fin a) (Fin b) (Fin c)→ℂ :=
    fun (e,s)=>s.elim (u e) (Sum.elim (V e) (w e))
  refine ⟨q,?_⟩
  funext ⟨i,j,k⟩
  rw [tangent_action1140]
  simpa [q,v] using (hT i j k).symm

/-- Convert the actual tangent on disjoint union indices to the official
bounded-grid tensor indices. The marks are selected before the tensor. -/
theorem grid_of_full_tangent1140 {a b c r : ℕ}
    (x : (Fin r⊕Fin a)→Fin a→ℂ)
    (y : (Fin r⊕Fin a)→Plus (Fin b)→ℂ)
    (z : (Fin r⊕Fin a)→Plus (Fin c)→ℂ)
    (h : Function.Surjective (tangent1140 x y z).mulVec) :
    GridSpan a (b+2) (c+2) (r+a) := by
  let e : (Fin r⊕Fin a) ≃ Fin (r+a) := finSumFinEquiv
  let eb : Plus (Fin b) ≃ Fin (b+2) := finSumFinEquiv
  let ec : Plus (Fin c) ≃ Fin (c+2) := finSumFinEquiv
  apply grid_of_complex
  refine ⟨fun t i=>x (e.symm t) i,fun t j=>y (e.symm t) (eb.symm j),
    fun t k=>z (e.symm t) (ec.symm k),?_⟩
  intro T
  obtain ⟨q,hq⟩ := h (fun (i,j,k)=>T i (eb j) (ec k))
  refine ⟨fun t i=>q (e.symm t,.inl i),fun t j=>q (e.symm t,.inr (.inl (eb.symm j))),
    fun t k=>q (e.symm t,.inr (.inr (ec.symm k))),?_⟩
  intro i j k
  have hh := congrFun hq (i,eb.symm j,ec.symm k)
  rw [tangent_action1140] at hh
  simp only [Equiv.apply_symm_apply] at hh
  let f (t : Fin r⊕Fin a) := q (t,.inl i)*(y t (eb.symm j)*z t (ec.symm k)) +
      x t i*(q (t,.inr (.inl (eb.symm j)))*z t (ec.symm k)) +
      x t i*(y t (eb.symm j)*q (t,.inr (.inr (ec.symm k))))
  change T i j k = ∑ t : Fin (r+a), f (e.symm t)
  rw [e.symm.sum_comp]
  exact hh.symm


/-- Consume the genuine quotient witness together with the old S
witness. The common chart is the full original enlarged raw variable
space; the chosen point need not have the old edge specialization. -/
theorem grid_step_of_quotient1140 {a b c r : ℕ}
    (old : GridSpan a b c r) (s : Fin a→ℂ)
    (hQ : ∃ v : FullRaw (Fin r) (Fin a) (Fin b) (Fin c)→ℂ,
      Function.Surjective ((quotientTangent1140 s).map (eval v)).mulVec) :
    GridSpan a (b+2) (c+2) (r+a) := by
  obtain ⟨w,hO,hN⟩ := common_two1140 oldTangent1140 (quotientTangent1140 s)
      (old_matrix_of_grid1140 old) hQ
  have hh := full_actual_of_old_quotient1140 s w hO hN
  rw [fullTangent1140,tangent_map1140] at hh
  exact grid_of_full_tangent1140 _ _ _ hh

#print axioms common_two1140
#print axioms old_matrix_of_grid1140
#print axioms grid_of_full_tangent1140
#print axioms grid_step_of_quotient1140
end RectangularH3.WidthStep
