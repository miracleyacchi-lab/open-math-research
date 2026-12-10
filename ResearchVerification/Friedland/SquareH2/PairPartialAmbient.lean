import ResearchVerification.Friedland.SquareH2.PartialNormalizedAmbient
import ResearchVerification.Friedland.SquareH2.PairLocalMinrank

/-! The exact total-pair scalar gate on normalized pair blocks.
Only k actual marked diagonal equations are used. The extra m-k
columns in the partial normalization are auxiliary basis choices,
not additional radial pairs. The intrinsic minimum contraction
rank follows by combining this with the checked sparse
first-rank-one exclusion on the same external coordinates. -/

namespace ResearchVerification.Friedland.SquareH2.PairPartialAmbient

open Matrix MvPolynomial PairOwnConormal PairLocalMinrank
open scoped BigOperators Classical

variable {I U R : Type} [Fintype I] [Fintype U] [Fintype R]

noncomputable def axisCode : Axis I U ≃ Fin (Fintype.card (Axis I U)) :=
  Fintype.equivFin _

noncomputable def markedCode : Fin (Fintype.card I) ↪ Fin (Fintype.card (Axis I U)) :=
  ⟨fun i => axisCode (U:=U) (.inl ((Fintype.equivFin I).symm i)),
    fun _i _j H => (Fintype.equivFin I).symm.injective
      (Sum.inl.inj ((axisCode (U:=U)).injective H))⟩

noncomputable def varsCode :
    NormalizedAmbientMinrank.External (Fintype.card (Axis I U)) (Fintype.card R)
      ≃ Points I U R :=
  (Fintype.equivFin R).symm.prodCongr
    ((axisCode (I:=I) (U:=U)).symm.sumCongr (axisCode (I:=I) (U:=U)).symm)

/-- The original tensor radial variables have a nonzero polynomial
open on which every contraction of rank at most H is zero,
using the total count k+E. -/
theorem scalar_open (t : I → ℂ) (H : ℕ)
    (hH : 0 < H) (hm : H ≤ Fintype.card (Axis I U))
    (hbudget : H*(2*Fintype.card (Axis I U)-H) ≤ Fintype.card I+Fintype.card R) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor I U,Conditions t F → Radial v F →
          ∀ a : Fin 2 → ℂ,(contraction F a).rank ≤ H → contraction F a=0 := by
  classical
  obtain ⟨P,hP,hgood⟩ := PartialNormalizedAmbient.normalized_open
    (E:=Fintype.card R) (markedCode (I:=I) (U:=U)) H hH hm hbudget
  let V := varsCode (I:=I) (U:=U) (R:=R)
  let e := axisCode (I:=I) (U:=U)
  let r := Fintype.equivFin R
  have hQ : rename V P ≠ 0 := by
    intro hz
    apply hP
    apply rename_injective V V.injective
    simpa only [map_zero] using hz
  refine ⟨rename V P,hQ,?_⟩
  intro v hv F hF hr a hRank
  rw [eval_rename] at hv
  let M := contraction F a
  let N := M.submatrix e.symm e.symm
  have hN : N.rank ≤ H := by
    rw [Matrix.rank_submatrix]
    exact hRank
  have hd (i : Fin (Fintype.card I)) :
      N (markedCode (I:=I) (U:=U) i) (markedCode (I:=I) (U:=U) i)=0 := by
    change M (e.symm (e (.inl ((Fintype.equivFin I).symm i))))
      (e.symm (e (.inl ((Fintype.equivFin I).symm i))))=0
    simp only [Equiv.symm_apply_apply]
    change (∑ l,a l*F (l,.inl ((Fintype.equivFin I).symm i),
      .inl ((Fintype.equivFin I).symm i)))=0
    simp [hF.1]
  have hrad (i : Fin (Fintype.card R)) :
      (∑ j,∑ k,N j k*(v ∘ V) (i,.inl j)*(v ∘ V) (i,.inr k))=0 := by
    change (∑ j,∑ k,M (e.symm j) (e.symm k)*
      v (r.symm i,.inl (e.symm j))*v (r.symm i,.inr (e.symm k)))=0
    calc
      _ = ∑ j,∑ k : Axis I U,M (e.symm j) k*
          v (r.symm i,.inl (e.symm j))*v (r.symm i,.inr k) := by
        apply Finset.sum_congr rfl
        intro j _
        exact e.symm.sum_comp (fun k => M (e.symm j) k*
          v (r.symm i,.inl (e.symm j))*v (r.symm i,.inr k))
      _ = ∑ j : Axis I U,∑ k : Axis I U,M j k*
          v (r.symm i,.inl j)*v (r.symm i,.inr k) :=
        e.symm.sum_comp (fun j : Axis I U => ∑ k : Axis I U,
          M j k*v (r.symm i,.inl j)*v (r.symm i,.inr k))
      _ = 0 := contraction_radial F v hr a (r.symm i)
  have hz := hgood (v ∘ V) hv N hN hd hrad
  ext i j
  have h := congrFun (congrFun hz (e i)) (e j)
  change M (e.symm (e i)) (e.symm (e j))=0 at h
  simpa only [Equiv.symm_apply_apply,Matrix.zero_apply] using h

/-- Exact common-open minrank on the local pair kernel, using the
total number of radial pairs rather than the number of external
ones alone. This suffices for the verified projective corank
argument; it does not assert the global schedule exists. -/
theorem minrank_open (t : I → ℂ)
    (hm : 2 ≤ Fintype.card (Axis I U))
    (hbudget : Fintype.card (Axis I U)+Fintype.card (Axis I U)-1 ≤
      Fintype.card I+Fintype.card R)
    (hs : ∀ g : Option I,Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card R) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor I U,Conditions t F → Radial v F → F ≠ 0 →
          MultiRadialSelection.Minrank (fun l i j => F (l,i,j)) := by
  obtain ⟨A,hA,ha⟩ := scalar_open (U:=U) (R:=R) t 1 (by omega) (by omega)
    (by simpa only [one_mul,two_mul] using hbudget)
  obtain ⟨B,hB,hb⟩ := PairLocalMinrank.rank_one_open (U:=U) (R:=R) t hs
  refine ⟨A*B,mul_ne_zero hA hB,?_⟩
  intro v hv F hF hr hn a hdir
  rw [map_mul] at hv
  have he : MultiRadialSelection.combination (fun l i j => F (l,i,j)) a =
      (contraction F a).transpose := rfl
  rw [he,Matrix.rank_transpose]
  by_contra! h
  have hz := ha v (left_ne_zero_of_mul hv) F hF hr a (by omega)
  exact hn (hb v (right_ne_zero_of_mul hv) F hF hr a hdir hz)

#print axioms scalar_open
#print axioms minrank_open

end ResearchVerification.Friedland.SquareH2.PairPartialAmbient
