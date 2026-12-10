import ResearchVerification.Friedland.SquareH2.PairExactCorank
import ResearchVerification.Friedland.SquareH2.PairPartialAmbient

/-! Reuse the already checked projective injection and rank-nullity
proof verbatim, with only its minrank input replaced by the partial
marked ambient gate. This discharges exact local pair corank for the
original total count k+E and the exact sparse carrier budget.
In grouped square schedules a>=8, B<=m, k<=m, the total condition
is automatic by PartialNormalizedAmbient.total_pair_budget.
There is no additional ambient-external count hypothesis, no
classification of exceptional common factors and no extra point. -/

namespace ResearchVerification.Friedland.SquareH2.PairLocalCorank

open PairOwnConormal PairLocalMinrank ProjectiveLinearRadial MvPolynomial
open scoped BigOperators

variable {I U R K : Type} [Fintype I] [Fintype U] [Fintype R] [Fintype K]

theorem injection_open_total (t : I → ℂ) (B : Coefficients K I U)
    (hc : ∀ k,Conditions t (basisTensor B k))
    (hi : LinearIndependent ℂ (basisTensor B))
    (hm : 2 ≤ Fintype.card (Axis I U))
    (hamb : Fintype.card (Axis I U)+Fintype.card (Axis I U)-1 ≤
      Fintype.card I+Fintype.card R)
    (hs : ∀ g : Option I,Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card R)
    (hN : Fintype.card K ≤ Fintype.card R*2) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        Function.Injective (evaluation B v).mulVec := by
  obtain ⟨A,hA,hmin⟩ := PairPartialAmbient.minrank_open (R:=R) t hm hamb hs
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
theorem rank_open_total (t : I → ℂ) (B : Coefficients K I U)
    (hc : ∀ k,Conditions t (basisTensor B k))
    (hi : LinearIndependent ℂ (basisTensor B))
    (hm : 2 ≤ Fintype.card (Axis I U))
    (hamb : Fintype.card (Axis I U)+Fintype.card (Axis I U)-1 ≤
      Fintype.card I+Fintype.card R)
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
  obtain ⟨Q,hQ,hgood⟩ := injection_open_total (R:=R) t D hc' hi' hm hamb hs (by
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

#print axioms injection_open_total
#print axioms rank_open_total

end ResearchVerification.Friedland.SquareH2.PairLocalCorank

namespace ResearchVerification.Friedland.SquareH2.PairExactCorank

open PairOwnConormal PairLocalMinrank PairLocalCorank MvPolynomial
open scoped BigOperators

variable {I U R : Type} [Fintype I] [Fintype U] [Fintype R]

theorem corank_open_total (t : I → ℂ) (G : ℕ)
    (hm : 2 ≤ Fintype.card (Axis I U))
    (hamb : Fintype.card (Axis I U)+Fintype.card (Axis I U)-1 ≤
      Fintype.card I+Fintype.card R)
    (hgroup : ∀ g : Option I,Nat.card (PairSupportCardinality.Group t g) ≤ G)
    (hbudget : (Fintype.card U+G)^2-G ≤ Fintype.card R) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        Module.finrank ℂ (LinearMap.ker (radialMap t v))=
          2*Fintype.card U*Fintype.card U+2*Fintype.card I*Fintype.card U+
            Nat.card (Same t)-2*Fintype.card R := by
  classical
  have hs (g : Option I) :
      Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card R := by
    rw [PairSupportCardinality.support_card]
    exact ((PairSupportCardinality.support_size_monotone
      (Fintype.card U)) (hgroup g)).trans hbudget
  obtain ⟨Q,hQ,hgood⟩ := PairLocalCorank.rank_open_total (R:=R) t (coeffs (U:=U) t)
    (basis_conditions t) (basis_independent t) hm hamb hs
  refine ⟨Q,hQ,?_⟩
  intro v hv
  have hr := hgood v hv
  rw [Fintype.card_fin] at hr
  have hr' : Module.finrank ℂ (LinearMap.range (radialMap t v))=
      min (Module.finrank ℂ (space (U:=U) t)) (2*Fintype.card R) := by
    rw [range_eq]
    exact hr
  have hk := (radialMap t v).finrank_range_add_finrank_ker
  rw [hr'] at hk
  have hd := PairOwnConormal.finrank_eq (U:=U) t
  rw [← hd]
  omega

#print axioms corank_open_total

end ResearchVerification.Friedland.SquareH2.PairExactCorank

namespace ResearchVerification.Friedland.SquareH2.PairCorankTotalBudget

open PairOwnConormal PairLocalMinrank PairExactCorank MvPolynomial
open scoped BigOperators

/-- The original grouped schedule pair interface: own marks k,
actual outgoing count B, external count r-B-k, and incoming
maximum multiplicity G. All point counts are exact. -/
theorem schedule_corank_open (a m B k G : ℕ)
    (ha : 8 ≤ a) (hm : a ≤ m) (hB : B ≤ m) (hk : k ≤ m)
    (t : Fin k → ℂ)
    (hgroup : ∀ g : Option (Fin k),Nat.card (PairSupportCardinality.Group t g) ≤ G)
    (hcarrier : (m-k+G)^2-G ≤ SquareWidthAnchors.expected a m-B-k) :
    let E := SquareWidthAnchors.expected a m-B-k
    ∃ Q : MvPolynomial (Points (Fin k) (Fin (m-k)) (Fin E)) ℂ,Q ≠ 0 ∧
      ∀ v : Points (Fin k) (Fin (m-k)) (Fin E) → ℂ,eval v Q ≠ 0 →
        Module.finrank ℂ (LinearMap.ker (radialMap t v))=
          2*(m-k)*(m-k)+2*k*(m-k)+Nat.card (Same t)-2*E := by
  dsimp only
  let E := SquareWidthAnchors.expected a m-B-k
  have hdim : Fintype.card (Axis (Fin k) (Fin (m-k)))=m := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  have hb := (PartialNormalizedAmbient.total_pair_budget a m B k ha hm hB hk).2
  obtain ⟨Q,hQ,hgood⟩ := corank_open_total
    (I:=Fin k) (U:=Fin (m-k)) (R:=Fin E) t G
    (by rw [hdim]; omega)
    (by rw [hdim,Fintype.card_fin,Fintype.card_fin]; omega)
    hgroup (by simpa only [Fintype.card_fin] using hcarrier)
  refine ⟨Q,hQ,?_⟩
  intro v hv
  simpa only [Fintype.card_fin] using hgood v hv

#print axioms schedule_corank_open

end ResearchVerification.Friedland.SquareH2.PairCorankTotalBudget
