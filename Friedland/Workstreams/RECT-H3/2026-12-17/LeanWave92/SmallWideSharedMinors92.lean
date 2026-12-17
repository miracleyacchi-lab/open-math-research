import SmallWideCommonLocal91

namespace RectangularH3.SmallWide
open Matrix MvPolynomial Module
open scoped Matrix BigOperators
variable {K J V S : Type*} [Field K] [Infinite K] [Fintype J] [Fintype S]

/-- Different receivers may require different numbers of rows and may reuse
ambient middle slots. A single assignment to original source columns
makes every designated full-row minor nonzero. -/
theorem shared_physical_minors92
    (D : S → Type*) [∀ s,Fintype (D s)] [∀ s,DecidableEq (D s)]
    (A : ∀ s, Matrix (D s) J K) (slot : ∀ s, D s ↪ V)
    (h : ∀ s, LinearIndependent K (A s).row) :
    ∃ Y : Matrix J V K, ∀ s, (A s * Y.submatrix id (slot s)).det ≠ 0 := by
  classical
  let Xmat : Matrix J V (MvPolynomial (J × V) K) := fun j v => X (j,v)
  let B (s : S) : Matrix (D s) (D s) (MvPolynomial (J × V) K) :=
    (A s).map C * Xmat.submatrix id (slot s)
  have evB (Y : Matrix J V K) (s : S) :
      eval (fun jv : J × V => Y jv.1 jv.2) (B s).det =
        (A s * Y.submatrix id (slot s)).det := by
    let ev := eval (fun jv : J × V => Y jv.1 jv.2)
    change ev (B s).det = _
    have ha : ((A s).map C).map ev = A s := by
      ext j k
      exact eval_C _
    have hx : (Xmat.submatrix id (slot s)).map ev = Y.submatrix id (slot s) := by
      ext j k
      exact eval_X _
    have hm : (B s).map ev = A s * Y.submatrix id (slot s) := by
      change ((A s).map C * Xmat.submatrix id (slot s)).map ev = _
      rw [Matrix.map_mul,ha,hx]
    rw [ev.map_det]
    exact congrArg Matrix.det hm
  have hb (s : S) : (B s).det ≠ 0 := by
    intro hz
    have hr : (A s).rank = Fintype.card (D s) := by
      rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
      exact finrank_span_eq_card (h s)
    have hs : Function.Surjective (A s).mulVec := by
      change Function.Surjective (A s).mulVecLin
      apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_finrank_eq
      change (A s).rank = _
      rw [hr, Module.finrank_fintype_fun_eq_card]
    choose y hy using fun d : D s => hs ((1 : Matrix (D s) (D s) K).col d)
    let Y : Matrix J V K := fun j =>
      Function.extend (slot s) (fun d => y d j) (fun _ => 0)
    have hY : A s * Y.submatrix id (slot s) = 1 := by
      ext r d
      have hsub : Y.submatrix id (slot s) = (fun j d => y d j) := by
        ext j k
        change Function.extend (slot s) (fun d => y d j) (fun _ => 0) (slot s k) = y k j
        exact (slot s).injective.extend_apply _ _ _
      rw [hsub]
      exact congrFun (hy d) r
    have hev := evB Y s
    rw [hz,map_zero,hY,Matrix.det_one] at hev
    exact zero_ne_one hev
  have hprod : (∏ s, (B s).det) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hb s
  have hsome : ∃ x : J × V → K, eval x (∏ s, (B s).det) ≠ 0 := by
    by_contra! hh
    apply hprod
    apply MvPolynomial.funext
    intro x
    simpa only [map_zero] using hh x
  obtain ⟨x,hx⟩ := hsome
  refine ⟨fun j v => x (j,v),fun s hz => hx ?_⟩
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ s)
  exact (evB (fun j v => x (j,v)) s).trans hz

#print axioms shared_physical_minors92
end RectangularH3.SmallWide
