import GF3WideSplit

namespace RectangularH3.GF3Wide
open Matrix

private theorem onto_of_prod_one {m n : ℕ}
    (A : Mat m n) (B : Mat n m) (h : A*B=1) :
    Function.Surjective A.mulVec := by
  intro x
  exact ⟨B.mulVec x, by rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]⟩

private theorem prod_one_of_onto {m n : ℕ}
    (A : Mat m n) (h : Function.Surjective A.mulVec) :
    ∃ B : Mat n m, A*B=1 := by
  classical
  choose col hc using (fun j : Fin m => h (Pi.single j 1))
  let B : Mat n m := Matrix.of (fun i j => col j i)
  refine ⟨B,Matrix.ext fun i j => ?_⟩
  have hx := congrArg (fun v : Fin m → F => v i) (hc j)
  simpa [Matrix.mul_apply,Matrix.mulVec, dotProduct, B, Pi.single_apply, Matrix.one_apply,eq_comm]
    using hx

private theorem split_project_second {m n e : ℕ}
    (A : Mat m n) (Q : Mat e m) (S : Mat m e) (hA : Q*A=0)
    (v : Fin (n+e) → F) :
    Q.mulVec ((flatCols A S).mulVec v) =
      (Q*S).mulVec (fun j => v (finSumFinEquiv (.inr j))) := by
  rw [flatCols_mulVec,Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hA,
    Matrix.zero_mulVec,zero_add]

theorem section_from_surj_and_full {m n e : ℕ}
    (A : Mat m n) (Q : Mat e m) (S : Mat m e) (B : Mat (n+e) m)
    (hA : Q*A=0) (hB : flatCols A S*B=1)
    (hQ : Function.Surjective Q.mulVec) :
    ∃ (T : Mat m e) (C : Mat (n+e) m), Q*T=1 ∧ flatCols A T*C=1 := by
  classical
  have hAS := onto_of_prod_one _ _ hB
  have hproj := split_project_second A Q S hA
  have hQS : Function.Surjective (Q*S).mulVec := by
    intro y
    obtain ⟨x,hx⟩ := hQ y
    obtain ⟨v,hv⟩ := hAS x
    refine ⟨fun j => v (finSumFinEquiv (.inr j)), ?_⟩
    exact (hproj v).symm.trans ((congrArg Q.mulVec hv).trans hx)
  have hI : Function.Injective (Q*S).mulVec := Finite.injective_iff_surjective.mpr hQS
  have hK : ∀ x, Q.mulVec x = 0 → ∃ u, A.mulVec u=x := by
    intro x hx
    obtain ⟨v,hv⟩ := hAS x
    have hzero := (hproj v).symm.trans ((congrArg Q.mulVec hv).trans hx)
    have hv0 : (fun j : Fin e => v (finSumFinEquiv (.inr j))) = (0 : Fin e → F) :=
      hI (hzero.trans (Matrix.mulVec_zero (Q*S)).symm)
    rw [flatCols_mulVec,hv0,Matrix.mulVec_zero,add_zero] at hv
    exact ⟨_,hv⟩
  obtain ⟨T,hT⟩ := prod_one_of_onto _ hQ
  have hAT : Function.Surjective (flatCols A T).mulVec := by
    intro x
    let y := Q.mulVec x
    have h0 : Q.mulVec (x - T.mulVec y)=0 := by
      rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hT,Matrix.one_mulVec,show Q.mulVec x=y from rfl,sub_self]
    obtain ⟨u,hu⟩ := hK _ h0
    let f (j : Fin (n+e)) : F := (finSumFinEquiv.symm j).elim u y
    refine ⟨f,?_⟩
    rw [flatCols_mulVec]
    simp only [f,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    rw [hu,sub_add_cancel]
  obtain ⟨C,hC⟩ := prod_one_of_onto _ hAT
  exact ⟨T,C,hT,hC⟩

#print axioms section_from_surj_and_full
end RectangularH3.GF3Wide
