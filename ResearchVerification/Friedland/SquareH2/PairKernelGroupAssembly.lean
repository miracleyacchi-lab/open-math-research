import ResearchVerification.Friedland.SquareH2.PairCorankTotalBudget
import ResearchVerification.Friedland.SquareH2.GroupedScheduleCapacity

/-! The actual local normalized two-plane detector. First choose
the non-outgoing radial coordinates on the common corank and
minrank open. Then take a basis of their ACTUAL kernel, and apply
the grouped detector to that fixed linear coefficient family.
The outgoing long pairs are disjoint from the already chosen
external pairs, and are used only once.

This is the local geometric connection needed by the existing
even/odd grouped schedule. It deliberately does not assert the
global block/label embeddings or the all-axis schedule theorem. -/

namespace ResearchVerification.Friedland.SquareH2.PairKernelGroupAssembly

open Matrix MvPolynomial PairOwnConormal PairLocalMinrank PairExactCorank
open scoped BigOperators Classical

variable {I U E O : Type}
variable [Fintype I] [Fintype U] [Fintype E] [Fintype O]

noncomputable abbrev Ker (t : I → ℂ) (v : Points I U E → ℂ) :=
  LinearMap.ker (radialMap t v)

noncomputable def kerBasis (t : I → ℂ) (v : Points I U E → ℂ) :
    Module.Basis (Fin (Module.finrank ℂ (Ker t v))) ℂ (Ker t v) := by
  classical
  letI : Module.Free ℂ (Ker t v) := Module.Free.of_divisionRing ℂ (Ker t v)
  exact Module.finBasis ℂ (Ker t v)

noncomputable def kerCoeff (t : I → ℂ) (v : Points I U E → ℂ) :
    ProjectiveLinearRadial.Coeff (Fin (Module.finrank ℂ (Ker t v)))
      (Axis I U) (Axis I U) 2 :=
  fun k l i j => ((kerBasis t v k).val).val (l,i,j)

omit [Fintype E] in
theorem value_basis (t : I → ℂ) (v : Points I U E → ℂ) (F : Ker t v) :
    ProjectiveLinearRadial.value (kerCoeff t v) ((kerBasis t v).equivFun F)=
      fun l i j => F.val.val (l,i,j) := by
  classical
  let b := kerBasis t v
  have H := b.sum_equivFun F
  funext l i j
  have h := congrArg (fun X : Ker t v => X.val.val (l,i,j)) H
  simpa only [ProjectiveLinearRadial.value,kerCoeff,b,Submodule.coe_sum,
    Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h

omit [Fintype E] in
/-- Turn a given actual kernel dimension and intrinsic minrank
into one common nonzero outgoing-group polynomial. -/
theorem outgoing_open (t : I → ℂ) (v : Points I U E → ℂ)
    (L : O → Type) [∀ r,Fintype (L r)]
    (a b : O → Fin 2 → ℂ)
    (ha : ∀ r,a r ≠ 0)
    (hab : ∀ r (mu : ℂ),(fun l => b r l-mu*a r l) ≠ 0)
    (G B S : ℕ)
    (hg : ∀ r,2 ≤ Fintype.card (L r))
    (hG : ∀ r,Fintype.card (L r) ≤ G)
    (hB : GroupedScheduleCapacity.outgoingCount (fun r => Fintype.card (L r))=B)
    (hS : GroupedScheduleCapacity.carry (fun r => Fintype.card (L r))=S)
    (hdim : Module.finrank ℂ (Ker t v) ≤ 2*B+S)
    (hmin : ∀ F : Tensor I U,Conditions t F → Radial v F → F ≠ 0 →
      ∀ d : Fin 2 → ℂ,d ≠ 0 → 2*G-1 ≤ (contraction F d).rank) :
    ∃ Q : MvPolynomial (Σ r,L r × (Axis I U ⊕ Axis I U)) ℂ,Q ≠ 0 ∧
      ∀ (y z : ∀ r,L r → Axis I U → ℂ),
        eval (fun q : Σ r,L r × (Axis I U ⊕ Axis I U) =>
          GroupChartComposition.actual (y q.1) (z q.1) q.2) Q ≠ 0 →
        ∀ F : Tensor I U,Conditions t F → Radial v F →
          (∀ r,GroupChartCover.Incident
            (MultiRadialSelection.combination (fun l i j => F (l,i,j)) (a r))
            (MultiRadialSelection.combination (fun l i j => F (l,i,j)) (b r))
            (y r) (z r)) → F=0 := by
  classical
  let K := Fin (Module.finrank ℂ (Ker t v))
  have hcard : Fintype.card K ≤ 2*B+S := by
    simpa only [K,Fintype.card_fin] using hdim
  obtain ⟨Q,hQ,hgood⟩ := GroupedScheduleCapacity.pair_schedule_open
    L (kerCoeff t v) a b ha hab G B S hg hG hB hS hcard
  refine ⟨Q,hQ,?_⟩
  intro y z hv F hF hrad hinc
  by_contra hnon
  let F₀ : Ker t v := ⟨⟨F,hF⟩,(ker_iff t v ⟨F,hF⟩).mpr hrad⟩
  let f : K → ℂ := (kerBasis t v).equivFun F₀
  have he : ProjectiveLinearRadial.value (kerCoeff t v) f=
      fun l i j => F (l,i,j) := value_basis t v F₀
  have hrank (d : Fin 2 → ℂ) (hd : d ≠ 0) :
      2*G-1 ≤ (MultiRadialSelection.combination
        (ProjectiveLinearRadial.value (kerCoeff t v) f) d).rank := by
    rw [he,show MultiRadialSelection.combination (fun l i j => F (l,i,j)) d=
      (contraction F d).transpose from rfl,Matrix.rank_transpose]
    exact hmin F hF hrad hnon d hd
  have hi : ∀ r,GroupChartCover.Incident
      (MultiRadialSelection.combination (ProjectiveLinearRadial.value (kerCoeff t v) f) (a r))
      (MultiRadialSelection.combination (ProjectiveLinearRadial.value (kerCoeff t v) f) (b r))
      (y r) (z r) := by
    simpa only [he] using hinc
  have hz := hgood y z hv f hrank hi
  have hzero : (kerBasis t v).equivFun (0 : Ker t v)=0 :=
    (kerBasis t v).equivFun.map_zero
  have h₀ : F₀=0 := (kerBasis t v).equivFun.injective
    (hz.trans hzero.symm)
  exact hnon (congrArg (fun X : Ker t v => X.val.val) h₀)

/-- The exact corank and minrank opens coexist on the same
non-outgoing tuple. The outgoing tuple is then chosen for the
actual resulting kernel, not for an unrelated family. -/
theorem local_detector (t : I → ℂ) (Gin : ℕ)
    (L : O → Type) [∀ r,Fintype (L r)]
    (a b : O → Fin 2 → ℂ)
    (ha : ∀ r,a r ≠ 0)
    (hab : ∀ r (mu : ℂ),(fun l => b r l-mu*a r l) ≠ 0)
    (G B S : ℕ)
    (hg : ∀ r,2 ≤ Fintype.card (L r))
    (hG : ∀ r,Fintype.card (L r) ≤ G)
    (hB : GroupedScheduleCapacity.outgoingCount (fun r => Fintype.card (L r))=B)
    (hS : GroupedScheduleCapacity.carry (fun r => Fintype.card (L r))=S)
    (hm : 2 ≤ Fintype.card (Axis I U))
    (htotal : 2*Fintype.card (Axis I U)-1 ≤ Fintype.card I+Fintype.card E)
    (hin : ∀ g : Option I,Nat.card (PairSupportCardinality.Group t g) ≤ Gin)
    (hcarrier : (Fintype.card U+Gin)^2-Gin ≤ Fintype.card E)
    (hdeficit : 2*Fintype.card U*Fintype.card U+
      2*Fintype.card I*Fintype.card U+Nat.card (Same t)-2*Fintype.card E ≤ 2*B+S)
    (hgate : ∃ P : MvPolynomial (Points I U E) ℂ,P ≠ 0 ∧
      ∀ v : Points I U E → ℂ,eval v P ≠ 0 →
        ∀ F : Tensor I U,Conditions t F → Radial v F → F ≠ 0 →
          ∀ d : Fin 2 → ℂ,d ≠ 0 → 2*G-1 ≤ (contraction F d).rank) :
    ∃ (v : Points I U E → ℂ) (y z : ∀ r,L r → Axis I U → ℂ),
      ∀ F : Tensor I U,Conditions t F → Radial v F →
        (∀ r,GroupChartCover.Incident
          (MultiRadialSelection.combination (fun l i j => F (l,i,j)) (a r))
          (MultiRadialSelection.combination (fun l i j => F (l,i,j)) (b r))
          (y r) (z r)) → F=0 := by
  classical
  obtain ⟨A,hA,hcorank⟩ := corank_open_total (R:=E) t Gin hm
    (by simpa only [two_mul] using htotal) hin hcarrier
  obtain ⟨P,hP,hmin⟩ := hgate
  have hex : ∃ v : Points I U E → ℂ,eval v (A*P) ≠ 0 := by
    by_contra! hz
    apply mul_ne_zero hA hP
    apply MvPolynomial.funext
    intro v
    rw [hz v,map_zero]
  obtain ⟨v,hv⟩ := hex
  rw [map_mul] at hv
  have hd : Module.finrank ℂ (Ker t v) ≤ 2*B+S := by
    change Module.finrank ℂ (LinearMap.ker (radialMap t v)) ≤ _
    rw [hcorank v (left_ne_zero_of_mul hv)]
    exact hdeficit
  obtain ⟨Q,hQ,hgood⟩ := outgoing_open t v L a b ha hab G B S hg hG hB hS hd
    (hmin v (right_ne_zero_of_mul hv))
  have hex' : ∃ w : (Σ r,L r × (Axis I U ⊕ Axis I U)) → ℂ,eval w Q ≠ 0 := by
    by_contra! hz
    apply hQ
    apply MvPolynomial.funext
    intro w
    rw [hz w,map_zero]
  obtain ⟨w,hw⟩ := hex'
  let y (r : O) (l : L r) (i : Axis I U) := w ⟨r,l,.inl i⟩
  let z (r : O) (l : L r) (i : Axis I U) := w ⟨r,l,.inr i⟩
  have he : (fun q : Σ r,L r × (Axis I U ⊕ Axis I U) =>
      GroupChartComposition.actual (y q.1) (z q.1) q.2)=w := by
    funext q
    rcases q with ⟨r,l,i|i⟩ <;> rfl
  refine ⟨v,y,z,hgood y z (by rw [he]; exact hw)⟩

/-- The no-outgoing case is exact corank zero and needs no minrank
hypothesis beyond the total-budget corank gate. -/
theorem terminal_detector (t : I → ℂ) (Gin : ℕ)
    (hm : 2 ≤ Fintype.card (Axis I U))
    (htotal : 2*Fintype.card (Axis I U)-1 ≤ Fintype.card I+Fintype.card E)
    (hin : ∀ g : Option I,Nat.card (PairSupportCardinality.Group t g) ≤ Gin)
    (hcarrier : (Fintype.card U+Gin)^2-Gin ≤ Fintype.card E)
    (hzero : 2*Fintype.card U*Fintype.card U+
      2*Fintype.card I*Fintype.card U+Nat.card (Same t) ≤ 2*Fintype.card E) :
    ∃ v : Points I U E → ℂ,
      ∀ F : Tensor I U,Conditions t F → Radial v F → F=0 := by
  classical
  obtain ⟨Q,hQ,hcorank⟩ := corank_open_total (R:=E) t Gin hm
    (by simpa only [two_mul] using htotal) hin hcarrier
  have hex : ∃ v : Points I U E → ℂ,eval v Q ≠ 0 := by
    by_contra! hz
    apply hQ
    apply MvPolynomial.funext
    intro v
    rw [hz v,map_zero]
  obtain ⟨v,hv⟩ := hex
  have hdim : Module.finrank ℂ (Ker t v)=0 := by
    change Module.finrank ℂ (LinearMap.ker (radialMap t v))=0
    rw [hcorank v hv,Nat.sub_eq_zero_of_le hzero]
  have hK : Subsingleton (Ker t v) := Module.finrank_zero_iff.mp hdim
  refine ⟨v,?_⟩
  intro F hF hrad
  let X : Ker t v := ⟨⟨F,hF⟩,(ker_iff t v ⟨F,hF⟩).mpr hrad⟩
  let _ : Subsingleton (Ker t v) := hK
  exact congrArg (fun X : Ker t v => X.val.val) (Subsingleton.elim X 0)

#print axioms value_basis
#print axioms outgoing_open
#print axioms local_detector
#print axioms terminal_detector

end ResearchVerification.Friedland.SquareH2.PairKernelGroupAssembly
