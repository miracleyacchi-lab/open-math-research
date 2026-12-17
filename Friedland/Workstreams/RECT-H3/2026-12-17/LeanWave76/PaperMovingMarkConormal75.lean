import PaperMovingTwoMarks75
namespace RectangularH3.Paper
section
variable {K : Type*} [Field K] {a b : ℕ}
theorem moving_mark_no_conormal75 (r : MarkedVar75 a b → K)
    (hDet : MvPolynomial.eval r (movingTwoRows75 (K:=K)).det ≠ 0)
    (F : (PairCell74 a b → K) →ₗ[K] K)
    (hx : ∀ (i : Fin 2) (y : Fin b → K),
      F (pairProduct74 (fun x => r (Sum.inl i,Sum.inl x)) y) = 0)
    (hy : ∀ (i : Fin 2) (x : Fin a → K),
      F (pairProduct74 x (fun y => r (Sum.inl i,Sum.inr y))) = 0)
    (hTail : ∀ g : Fin (a-2) × Fin (b-2),
      F (pairProduct74 (fun x => r (Sum.inr g,Sum.inl x)) (fun y => r (Sum.inr g,Sum.inr y))) = 0) :
    F = 0 := by
  let M := (movingTwoRows75 (K:=K)).map (MvPolynomial.eval r)
  have hn : M.det ≠ 0 := by
    rw [RingHom.map_det] at hDet
    exact hDet
  have hli : LinearIndependent K M.row :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  have hs : Submodule.span K (Set.range M.row) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (Module.finrank_fintype_fun_eq_card K).symm
  have hrow (p : PairCell74 a b) : F (M.row p)=0 := by
    by_cases h : p.1.val<2
    · let i : Fin 2 := ⟨p.1.val,h⟩
      have he : M.row p =
          pairProduct74 (fun x => r (Sum.inl i, Sum.inl x)) (axisUnit74 p.2) := by
        funext q
        change MvPolynomial.eval r (movingTwoRows75 p q) =
          r (Sum.inl i, Sum.inl q.1) * (Pi.single p.2 (1:K) : Fin b → K) q.2
        simp only [movingTwoRows75,Matrix.of_apply,dif_pos h,map_mul,MvPolynomial.eval_X]
        by_cases hq : q.2=p.2 <;> simp [i,hq]
      rw [he]
      exact hx i _
    · by_cases ht : p.2.val<2
      · let i : Fin 2 := ⟨p.2.val,ht⟩
        have he : M.row p =
            pairProduct74 (axisUnit74 p.1) (fun y => r (Sum.inl i, Sum.inr y)) := by
          funext q
          change MvPolynomial.eval r (movingTwoRows75 p q) =
            (Pi.single p.1 (1:K) : Fin a → K) q.1 * r (Sum.inl i,Sum.inr q.2)
          simp only [movingTwoRows75,Matrix.of_apply,dif_neg h,dif_pos ht,map_mul,MvPolynomial.eval_X]
          by_cases hq : q.1=p.1 <;> simp [i,hq]
        rw [he]
        exact hy i _
      · let g := unpad74 p (fun hh => hh.elim h ht)
        have he : M.row p =
            pairProduct74 (fun x => r (Sum.inr g,Sum.inl x)) (fun y => r (Sum.inr g,Sum.inr y)) := by
          funext q
          change MvPolynomial.eval r (movingTwoRows75 p q) = _
          simp only [movingTwoRows75,Matrix.of_apply,dif_neg h,dif_neg ht,map_mul,
            MvPolynomial.eval_X,pairProduct74,g]
        rw [he]
        exact hTail g
  have hk : Submodule.span K (Set.range M.row) ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact hrow p
  apply LinearMap.ext
  intro x
  exact hk (hs.symm ▸ (show x ∈ (⊤ : Submodule K (PairCell74 a b → K)) from Submodule.mem_top))
end
#print axioms moving_mark_no_conormal75
end RectangularH3.Paper
