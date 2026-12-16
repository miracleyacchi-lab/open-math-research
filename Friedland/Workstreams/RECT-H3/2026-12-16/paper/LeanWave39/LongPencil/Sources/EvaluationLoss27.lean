import BasisBudget27
import BasisShift27

/-! The uniform loss inequality in the product chart.
    No coefficient depends on an independently chosen set of marks:
    the basis row coordinates are adjoined *after* the rows are chosen. -/
namespace RectangularH3.FortyEight
open Set Algebra Module MvPolynomial
variable {K E A I J : Type*} [CommRing K] [Field E]
  [Algebra K E] [Fintype I] [Fintype A] [Fintype J]

set_option maxHeartbeats 700000 in
theorem evaluation_loss27 (D : Finset E) (z : I → A → E)
    (ha : AlgebraicIndependent K (fun q : I × A => z q.1 q.2))
    (p : J → MvPolynomial A (Algebra.adjoin K (D : Set E)))
    (hp : LinearIndependent E (fun j => map (algebraMap (Algebra.adjoin K (D : Set E)) E) (p j))) :
    min (Fintype.card J) (Fintype.card I - D.card) ≤
      finrank E (Submodule.span E (range (coefRows26 z p))) := by
  classical
  by_contra! hn
  obtain ⟨B,b,hbi,he,hb⟩ := exists_linearIndependent' E (coefRows26 z p)
  let _ := Fintype.ofInjective b hbi
  let v := finrank E (Submodule.span E (range (coefRows26 z p)))
  have hv : Fintype.card B = v := by
    rw [← finrank_span_eq_card hb,he]
  have hvJ : Fintype.card B < Fintype.card J := by omega
  let U := range b
  let O := Uᶜ
  let _ : Fintype O := inferInstance
  let Q := Algebra.adjoin K (range fun t : U × A => z t.1.val t.2)
  let S := Algebra.adjoin Q (D : Set E)
  let F := Algebra.adjoin K (D : Set E)
  have hFS : F ≤ S.restrictScalars K := Algebra.adjoin_le (fun _ h => Algebra.subset_adjoin h)
  let toS : F →+* S := (Subalgebra.inclusion hFS).toRingHom
  let p' (j : J) := map toS (p j)
  have hcp (j : J) : map (algebraMap S E) (p' j) = map (algebraMap F E) (p j) := by
    unfold p'
    rw [map_map]
    rfl
  have hrow (i : I) : coefRows26 z p' i = coefRows26 z p i := by
    funext j
    change (aeval (z i)) (p' j) = aeval (z i) (p j)
    rw [aeval_def,aeval_def,eval₂_eq_eval_map,eval₂_eq_eval_map,hcp]
  let z₀ (t : B) (i : A) : Q :=
    ⟨z (b t) i, Algebra.subset_adjoin ⟨(⟨b t,mem_range_self t⟩,i),rfl⟩⟩
  have hz₀ (t : B) (i : A) : algebraMap Q E (z₀ t i) = z (b t) i := rfl
  have hspan (i : I) : coefRows26 z p' i ∈ Submodule.span E (range fun t => coefRows26 z p' (b t)) := by
    simp_rw [hrow]
    rw [show (fun t => coefRows26 z p (b t)) = coefRows26 z p ∘ b from rfl,he]
    exact Submodule.subset_span ⟨i,rfl⟩
  have hi : AlgebraicIndependent Q (fun q : O × A => z q.1.val q.2) :=
    basis_shift27 (K := K) U z ha
  have hp' : LinearIndependent E (fun j => map (algebraMap S E) (p' j)) := by
    simp_rw [hcp]
    exact hp
  have hbud := basis_budget27 (K := Q) (E := E) (O := O) (A := A) (B := B) (I := I)
    (J := J) D z b (fun i => i.val) z₀ hz₀ hi p' hp' hvJ hspan
  have hO : Fintype.card O = Fintype.card I - v := by
    have hu : Fintype.card U = Fintype.card B := Fintype.card_congr (Equiv.ofInjective b hbi).symm
    rw [Fintype.card_compl_set,← hv,hu]
  omega

#print axioms evaluation_loss27
end RectangularH3.FortyEight
