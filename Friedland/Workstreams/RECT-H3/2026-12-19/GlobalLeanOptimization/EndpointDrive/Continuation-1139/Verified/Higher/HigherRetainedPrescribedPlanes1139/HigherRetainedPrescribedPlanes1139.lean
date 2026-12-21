import HigherRetainedSharedVectors1104
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace RectangularH3.LowDeficit
open Module LinearMap

abbrev HigherIncidentCross (H : Type*) (i : H) :=
  {q : HigherCrossCell H // q.val.1 = i ∨ q.val.2 = i}

/-- The selected mark reads its own private row/column and each literal
incident shared cell from one common retained array. -/
def higherRetainedIncidentCell {H I J : Type*} (i : H) :
    ((J ⊕ I) ⊕ HigherIncidentCross H i) → HigherRetainedRecordCells H I J :=
  Sum.elim (Sum.elim (fun j => .inl (i,j)) (fun j => .inr (.inl (j,i))))
    (fun q => .inr (.inr q.val))

private theorem higher_incident_cross_card1139 {H : Type*} [Fintype H] (i : H)
    [Fintype (HigherIncidentCross H i)] :
    Fintype.card (HigherIncidentCross H i) = 2 * (Fintype.card H-1) := by
  classical
  let out (q : HigherIncidentCross H i) : Bool × {j : H // j ≠ i} :=
    if h : q.val.val.1 = i then
      (false, ⟨q.val.val.2, fun he => q.val.property (h.trans he.symm)⟩)
    else (true,⟨q.val.val.1,h⟩)
  let ins (q : Bool × {j : H // j ≠ i}) : HigherIncidentCross H i :=
    if q.1 then ⟨⟨(q.2.val,i),q.2.property⟩,Or.inr rfl⟩
    else ⟨⟨(i,q.2.val),Ne.symm q.2.property⟩,Or.inl rfl⟩
  have hLeft (q : HigherIncidentCross H i) : ins (out q) = q := by
    apply Subtype.ext
    apply Subtype.ext
    by_cases h : q.val.val.1 = i
    · have ho : out q = (false,⟨q.val.val.2,fun he => q.val.property (h.trans he.symm)⟩) :=
        dif_pos h
      rw [ho]
      exact Prod.ext h.symm rfl
    · have he := q.property.resolve_left h
      have ho : out q = (true,⟨q.val.val.1,h⟩) := dif_neg h
      rw [ho]
      exact Prod.ext rfl he.symm
  have hRight (q : Bool × {j : H // j ≠ i}) : out (ins q) = q := by
    rcases q with ⟨q,j⟩
    cases q <;> simp [ins,out,j.property]
  let e : HigherIncidentCross H i ≃ Bool × {j : H // j ≠ i} :=
    ⟨out,ins,hLeft,hRight⟩
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_subtype_compl (fun j : H => j = i)]
  simp

private theorem higher_complete_private_slots1139
    {V A J : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype A] [Fintype J]
    (T : Submodule ℂ V) (a : A → V) (ha : ∀ j, a j ∈ T)
    (hli : LinearIndependent ℂ a) (hdim : Fintype.card J + Fintype.card A = finrank ℂ T) :
    ∃ b : J → V, Submodule.span ℂ (Set.range (Sum.elim b a)) = T := by
  let a' (j : A) : T := ⟨a j,ha j⟩
  have hli' : LinearIndependent ℂ a' := LinearIndependent.of_comp T.subtype hli
  let P := Submodule.span ℂ (Set.range a')
  obtain ⟨Q,hPQ⟩ := Submodule.exists_isCompl P
  have hq := Submodule.finrank_add_eq_of_isCompl hPQ
  change finrank ℂ (Submodule.span ℂ (Set.range a')) + finrank ℂ Q = finrank ℂ T at hq
  rw [finrank_span_eq_card hli'] at hq
  let basis := (finBasis ℂ Q).reindex (Fintype.equivFinOfCardEq
    (by omega : Fintype.card J = finrank ℂ Q)).symm
  let b' (j : J) : T := (basis j).val
  have hb : Submodule.span ℂ (Set.range b') = Q := by
    change Submodule.span ℂ (Set.range (Q.subtype ∘ basis)) = Q
    rw [Set.range_comp, ← Submodule.map_span, basis.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hspan : Submodule.span ℂ (Set.range (Sum.elim b' a')) = ⊤ := by
    rw [Set.Sum.elim_range, Submodule.span_union, hb]
    change Q ⊔ P = ⊤
    exact hPQ.symm.sup_eq_top
  refine ⟨fun j => (b' j).val,?_⟩
  have hm := congrArg (Submodule.map T.subtype) hspan
  rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype, ← Set.range_comp] at hm
  have he : T.subtype ∘ Sum.elim b' a' = Sum.elim (fun j => (b' j).val) a := by
    funext j
    cases j <;> rfl
  rwa [he] at hm

/-- Place the target quotient tangent planes in the actual shared/private
cell format. On every mark the literal retained cells give an independent
full frame, and a cross is never duplicated into independent values. -/
theorem higher_retained_record_prescribed_planes1139
    {H I J V : Type*} [Fintype H] [Fintype I] [Fintype J]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : H → Submodule ℂ V) (L : ℕ)
    (hRoom : ∀ i j : H, i ≠ j →
      2 * Fintype.card H < finrank ℂ ↥(T i ⊓ T j))
    (hT : ∀ i, finrank ℂ (T i) = L)
    (hL : Fintype.card J + Fintype.card I + 2 * (Fintype.card H-1) = L) :
    ∃ R : HigherRetainedRecordCells H I J → V, ∀ i,
      Submodule.span ℂ (Set.range (R ∘ higherRetainedIncidentCell i)) = T i ∧
      LinearIndependent ℂ (R ∘ higherRetainedIncidentCell i) := by
  classical
  let _ (i : H) : Fintype (HigherIncidentCross H i) := Fintype.ofFinite _
  obtain ⟨v,hv,hli⟩ := higher_retained_shared_vectors1104 T hRoom
  let ar (i : H) (q : HigherIncidentCross H i) := v q.val
  have har (i : H) (q : HigherIncidentCross H i) : ar i q ∈ T i := by
    rcases q.property with h|h
    · have hh : v q.val ∈ T q.val.val.1 := (hv q.val).1
      rwa [h] at hh
    · have hh : v q.val ∈ T q.val.val.2 := (hv q.val).2
      rwa [h] at hh
  have hdim (i : H) : Fintype.card (J ⊕ I) + Fintype.card (HigherIncidentCross H i) =
      finrank ℂ (T i) := by
    rw [Fintype.card_sum,higher_incident_cross_card1139,hT]
    exact hL
  choose b hb using fun i => higher_complete_private_slots1139
    (T i) (ar i) (har i) (hli i) (hdim i)
  let R : HigherRetainedRecordCells H I J → V :=
    Sum.elim (fun q => b q.1 (.inl q.2))
      (Sum.elim (fun q => b q.2 (.inr q.1)) v)
  refine ⟨R,fun i => ?_⟩
  have he : R ∘ higherRetainedIncidentCell i = Sum.elim (b i) (ar i) := by
    funext j
    rcases j with (j|j)
    · cases j <;> rfl
    · rfl
  have hs : Submodule.span ℂ (Set.range (R ∘ higherRetainedIncidentCell i)) = T i := by
    rw [he,hb]
  refine ⟨hs,linearIndependent_iff_card_eq_finrank_span.mpr ?_⟩
  rw [Fintype.card_sum,Set.finrank,hs]
  exact hdim i

#print axioms higher_retained_record_prescribed_planes1139
end RectangularH3.LowDeficit
