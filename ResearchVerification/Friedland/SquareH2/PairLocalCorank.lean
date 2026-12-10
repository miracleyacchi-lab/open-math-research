import ResearchVerification.Friedland.SquareH2.PairLocalMinrank
import ResearchVerification.Friedland.RankPivotSelection

/-! Exact rank lower bound for radial evaluations on an arbitrary
fixed independent family in the normalized pair conormal. The
ambient rank-one and exact support gates must both hold. Select
min(N,2E) basis vectors before choosing the external tuple.
Projectivization removes one parameter, so equality at N=2E is
included. No additional radial pairs are spent. -/

namespace ResearchVerification.Friedland.SquareH2.PairLocalCorank

open PairOwnConormal PairLocalMinrank ProjectiveLinearRadial MvPolynomial
open scoped BigOperators

variable {I U R K : Type} [Fintype I] [Fintype U] [Fintype R] [Fintype K]

abbrev Coefficients (K I U : Type) :=
  Coeff K (Axis I U) (Axis I U) 2

def basisTensor (B : Coefficients K I U) (k : K) : Tensor I U :=
  fun q => B k q.1 q.2.1 q.2.2

noncomputable def tensor (B : Coefficients K I U) (f : K → ℂ) :
    Tensor I U := ∑ k,f k • basisTensor B k

omit [Fintype I] [Fintype U] in
theorem tensor_apply (B : Coefficients K I U) (f : K → ℂ)
    (l : Fin 2) (i j : Axis I U) :
    tensor B f (l,i,j)=value B f l i j := by
  simp [tensor,basisTensor,value]

omit [Fintype I] [Fintype U] in
theorem tensor_conditions (t : I → ℂ) (B : Coefficients K I U)
    (h : ∀ k,Conditions t (basisTensor B k)) (f : K → ℂ) :
    Conditions t (tensor B f) := by
  change tensor B f ∈ space t
  unfold tensor
  exact (space t).sum_mem (fun k _ => (space t).smul_mem (f k) (h k))

omit [Fintype I] [Fintype U] in
theorem tensor_nonzero (B : Coefficients K I U)
    (h : LinearIndependent ℂ (basisTensor B)) (f : K → ℂ) (hf : f ≠ 0) :
    tensor B f ≠ 0 := by
  intro hz
  apply hf
  funext k
  exact Fintype.linearIndependent_iff.mp h f hz k

noncomputable def evaluation (B : Coefficients K I U)
    (v : Points I U R → ℂ) : Matrix (R × Fin 2) K ℂ :=
  fun q k => ∑ i,∑ j,B k q.2 i j*v (q.1,.inl i)*v (q.1,.inr j)

omit [Fintype R] in
theorem evaluation_apply (B : Coefficients K I U)
    (v : Points I U R → ℂ) (f : K → ℂ) (r : R) (l : Fin 2) :
    (evaluation B v).mulVec f (r,l)=
      ∑ i,∑ j,tensor B f (l,i,j)*v (r,.inl i)*v (r,.inr j) := by
  change (∑ k,(∑ i,∑ j,B k l i j*v (r,.inl i)*v (r,.inr j))*f k)=_
  simp only [tensor_apply,value,Finset.sum_mul]
  calc
    _ = ∑ i : Axis I U,∑ k : K,∑ j : Axis I U,
        B k l i j*v (r,.inl i)*v (r,.inr j)*f k := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

omit [Fintype R] in
theorem radial_of_zero (B : Coefficients K I U)
    (v : Points I U R → ℂ) (f : K → ℂ)
    (h : (evaluation B v).mulVec f=0) :
    Radial v (tensor B f) := by
  intro r l
  rw [← evaluation_apply]
  exact congrFun h (r,l)

omit [Fintype R] in
theorem actual_radial (B : Coefficients K I U)
    (v : Points I U R → ℂ) (f : K → ℂ) (h : Radial v (tensor B f)) (r : R) :
    (MultiRadialSelection.rows (value B f)
      (fun i => v (r,.inl i))).mulVec (fun j => v (r,.inr j))=0 := by
  funext l
  change (∑ j : Axis I U,(∑ i : Axis I U,value B f l i j*
    v (r,.inl i))*v (r,.inr j))=0
  simp_rw [← tensor_apply]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact h r l

/-- On a common nonzero polynomial open, every selected independent
family of at most 2E actual own-conormal tensors is detected. -/
theorem injection_open (t : I → ℂ) (B : Coefficients K I U)
    (hc : ∀ k,Conditions t (basisTensor B k))
    (hi : LinearIndependent ℂ (basisTensor B))
    (hm : 2 ≤ Fintype.card (Axis I U))
    (hamb : Fintype.card (Axis I U)+Fintype.card (Axis I U)-1 ≤ Fintype.card R)
    (hs : ∀ g : Option I,Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card R)
    (hN : Fintype.card K ≤ Fintype.card R*2) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        Function.Injective (evaluation B v).mulVec := by
  obtain ⟨A,hA,hmin⟩ := PairLocalMinrank.minrank_open (R:=R) t hm hamb hs
  obtain ⟨P,hP,hdet⟩ := projective_open (R:=R) B hm hm hN
  refine ⟨A*P,mul_ne_zero hA hP,?_⟩
  intro v hv
  rw [map_mul] at hv
  have hzero (f : K → ℂ) (hf : (evaluation B v).mulVec f=0) : f=0 := by
    by_contra hn
    have hr := radial_of_zero B v f hf
    have hF := tensor_conditions t B hc f
    have hne := tensor_nonzero B hi f hn
    have hM := hmin v (left_ne_zero_of_mul hv) (tensor B f) hF hr hne
    have he : (fun l i j => tensor B f (l,i,j))=value B f := by
      funext l i j
      exact tensor_apply B f l i j
    rw [he] at hM
    exact hn (hdet v (right_ne_zero_of_mul hv) f hM (actual_radial B v f hr))
  change Function.Injective (evaluation B v).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  exact LinearMap.ker_eq_bot'.mpr hzero

/-- The sharp rank permitted by dimensions in this sufficient
minrank regime. Select actual independent basis vectors, rather
than pretending the radial equations are all independent. -/
theorem rank_open (t : I → ℂ) (B : Coefficients K I U)
    (hc : ∀ k,Conditions t (basisTensor B k))
    (hi : LinearIndependent ℂ (basisTensor B))
    (hm : 2 ≤ Fintype.card (Axis I U))
    (hamb : Fintype.card (Axis I U)+Fintype.card (Axis I U)-1 ≤ Fintype.card R)
    (hs : ∀ g : Option I,Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card R) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        (evaluation B v).rank=min (Fintype.card K) (2*Fintype.card R) := by
  classical
  let h := min (Fintype.card K) (2*Fintype.card R)
  let e : Fin h ↪ K := ⟨fun i => (Fintype.equivFin K).symm
    (Fin.castLE (Nat.min_le_left _ _) i),
    fun i j H => Fin.ext (congrArg (fun a : Fin (Fintype.card K) => a.val)
      ((Fintype.equivFin K).symm.injective H))⟩
  let D : Coefficients (Fin h) I U := fun k => B (e k)
  have hc' (k : Fin h) : Conditions t (basisTensor D k) := hc (e k)
  have hi' : LinearIndependent ℂ (basisTensor D) := hi.comp e e.injective
  obtain ⟨Q,hQ,hgood⟩ := injection_open (R:=R) t D hc' hi' hm hamb hs (by
    rw [Fintype.card_fin]
    exact (Nat.min_le_right _ _).trans_eq (Nat.mul_comm _ _))
  refine ⟨Q,hQ,?_⟩
  intro v hv
  have he : evaluation D v=(evaluation B v).submatrix id e := by
    ext r k
    rfl
  have hr : (evaluation D v).rank=h := by
    change Module.finrank ℂ (LinearMap.range (evaluation D v).mulVecLin)=h
    rw [LinearMap.finrank_range_of_inj (hgood v hv),
      Module.finrank_pi,Fintype.card_fin]
  apply le_antisymm
  · apply le_min (Matrix.rank_le_card_width _)
    simpa only [Fintype.card_prod,Fintype.card_fin,mul_comm] using
      Matrix.rank_le_card_height (evaluation B v)
  · change h≤(evaluation B v).rank
    rw [he] at hr
    rw [← hr]
    exact Matrix.rank_submatrix_le _ _ _

#print axioms injection_open
#print axioms rank_open

end ResearchVerification.Friedland.SquareH2.PairLocalCorank
