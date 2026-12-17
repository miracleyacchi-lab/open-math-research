import ActualOutsideCost134
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! FORTYEIGHT: the contact-flag width is exactly the cost of a genuine
pair tangent in the common contact quotient, and its uniform bound does
not require generic equality of the widths at different labels. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Module Submodule
open scoped BigOperators
noncomputable section
variable {r a b c k N ρ : ℕ}

def actualPairTangent140 (z : Marks r a b c → ℂ) (i : Fin r) :
    Submodule ℂ (PairSpace a b ⧸ allRadials z) :=
  LinearMap.range (toQuot (xAt z i) (yAt z i) (allRadials z))

def actualContactWidth140 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (i : Fin r) : ℕ :=
  finrank ℂ (jointProjectedContact133 z T).dualAnnihilator -
    finrank ℂ ↥((jointProjectedContact133 z T).dualAnnihilator ⊓
      (actualPairTangent140 z i).dualAnnihilator)

private theorem quotient_intersection_dimension140
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S U : Submodule K V) :
    finrank K (U.map S.mkQ) + finrank K ↥(U ⊓ S) = finrank K U := by
  have h := (S.mkQ.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ker_mkQ,
    ← U.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  exact h

private theorem quotient_dual_flag_width140
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S U : Submodule K V) :
    finrank K (U.map S.mkQ) = finrank K S.dualAnnihilator -
      finrank K ↥(S.dualAnnihilator ⊓ U.dualAnnihilator) := by
  rw [← Submodule.dualAnnihilator_sup_eq]
  have hS := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  have hSU := Subspace.finrank_add_finrank_dualAnnihilator_eq (S ⊔ U)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq S U
  have hq := quotient_intersection_dimension140 S U
  rw [inf_comm U S] at hq
  omega

private theorem lifted_quotient_range_dim140
    {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V]
    (R : Submodule K V) (S : Submodule K (V ⧸ R)) (f : U →ₗ[K] V) :
    finrank K ((LinearMap.range f).map (S.comap R.mkQ).mkQ) =
      finrank K ((LinearMap.range (R.mkQ.comp f)).map S.mkQ) := by
  rw [← LinearMap.range_comp, ← LinearMap.range_comp]
  have h₁ := ((S.comap R.mkQ).mkQ.comp f).finrank_range_add_finrank_ker
  have h₂ := (S.mkQ.comp (R.mkQ.comp f)).finrank_range_add_finrank_ker
  have he : LinearMap.ker (S.mkQ.comp (R.mkQ.comp f)) =
      LinearMap.ker ((S.comap R.mkQ).mkQ.comp f) := by
    simp only [LinearMap.ker_comp, ker_mkQ]
    rfl
  rw [he] at h₂
  omega

private theorem splitPair_surj140 : Function.Surjective (splitPair a b) := by
  rintro ⟨u,v⟩
  exact ⟨Sum.elim u v, rfl⟩

/-- The raw cost in actual_moving_incidence_bound134 is precisely the dual
contact-flag codimension in the quotient by the same raw radial marks. -/
theorem selected_tangent_flag_width140 (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (s : Fin k ↪ Fin r) (l : Fin k) :
    finrank ℂ (selectedTangentImage134 z T s l) = actualContactWidth140 z T (s l) := by
  unfold selectedTangentImage134 actualContactWidth140 actualContactPreimage133 actualPairTangent140
  rw [lifted_quotient_range_dim140]
  have he :
      LinearMap.range (toQuot (xAt z (s l)) (yAt z (s l)) (allRadials z)) =
        LinearMap.range ((allRadials z).mkQ.comp (pairLift (xAt z (s l)) (yAt z (s l)))) := by
    unfold toQuot
    rw [← LinearMap.comp_assoc, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr splitPair_surj140)]
  rw [he]
  exact quotient_dual_flag_width140 _ _

/-- Exact w + dim(S∩T_i) = dim(T_i). No contact flag regularity,
or choice of an annihilator basis, is needed at this marked point. -/
theorem actual_contact_width_identity140 (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (i : Fin r) :
    actualContactWidth140 z T i +
      finrank ℂ ↥(actualPairTangent140 z i ⊓ jointProjectedContact133 z T) =
        finrank ℂ (actualPairTangent140 z i) := by
  rw [actualContactWidth140, ← quotient_dual_flag_width140]
  exact quotient_intersection_dimension140 _ _

theorem projected_contact_le_pair_tangent140 (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (i : Fin r) :
    ProjectedContact133 z T i ≤ actualPairTangent140 z i := by
  rintro _ ⟨u,_,rfl⟩
  exact ⟨u,rfl⟩

private theorem pair_scalings_in_radial_kernel140 (z : Marks r a b c → ℂ)
    (i : Fin r) :
    scales (xAt z i) (yAt z i) ≤
      LinearMap.ker (toQuot (xAt z i) (yAt z i) (allRadials z)) := by
  rintro _ ⟨p,rfl⟩
  rw [LinearMap.ker_comp, ker_mkQ, Submodule.mem_comap, LinearMap.comp_apply]
  have hr : radial (xAt z i) (yAt z i) ∈ allRadials z :=
    subset_span (Set.mem_range_self i)
  have he : pairLift (xAt z i) (yAt z i) (splitPair a b (scaling (xAt z i) (yAt z i) p))
      = (p.1+p.2) • radial (xAt z i) (yAt z i) := by
    funext j l
    simp [scaling,radial,pairLift,splitPair,lift]
    ring
  rw [he]
  exact smul_mem _ _ hr

theorem actual_pair_tangent_dimension_le140 (z : Marks r a b c → ℂ) (i : Fin r)
    (hx : xAt z i ≠ 0) (hy : yAt z i ≠ 0) :
    finrank ℂ (actualPairTangent140 z i) ≤ a+b-2 := by
  let f := toQuot (xAt z i) (yAt z i) (allRadials z)
  have hDom : finrank ℂ (PairIndex a b → ℂ) = a+b := by simp [PairIndex]
  have hl : 2 ≤ finrank ℂ (LinearMap.ker f) := by
    rw [← scales_two _ _ hx hy]
    exact Submodule.finrank_mono (pair_scalings_in_radial_kernel140 z i)
  have hEq : finrank ℂ (actualPairTangent140 z i) + finrank ℂ (LinearMap.ker f) = a+b :=
    f.finrank_range_add_finrank_ker.trans hDom
  omega

/-- At every nonzero transverse mark the projected pair tangent has its
exact expected dimension, not merely the upper bound. -/
theorem actual_pair_tangent_dimension_eq140 (z : Marks r a b c → ℂ) (i : Fin r)
    (hx : xAt z i ≠ 0) (hy : yAt z i ≠ 0)
    (htrans : LinearMap.range (pairLift (xAt z i) (yAt z i)) ⊓ allRadials z =
      span ℂ {radial (xAt z i) (yAt z i)}) :
    finrank ℂ (actualPairTangent140 z i) = a+b-2 := by
  have hDom : finrank ℂ (PairIndex a b → ℂ) = a+b := by simp [PairIndex]
  have h := (toQuot (xAt z i) (yAt z i) (allRadials z)).finrank_range_add_finrank_ker.trans hDom
  rw [exact_scales _ _ hx hy _ htrans,scales_two _ _ hx hy] at h
  change finrank ℂ (actualPairTangent140 z i) + 2 = a+b at h
  omega

/-- The exact contact-flag identity is simultaneous on the existing
strict-H3 transversality open, for every tensor used at the same marks. -/
theorem strict_actual_contact_flag_open140 (h : Strict a b c) :
    Contact.Generic (fun z : Marks (expected a b c) a b c → ℂ =>
      ∀ T i, actualContactWidth140 z T i +
        finrank ℂ ↥(actualPairTangent140 z i ⊓ jointProjectedContact133 z T) = a+b-2) := by
  have ha := h.first
  have hb := h.ordered₁
  have hr := actual_radial_open132 (c:=c) (strict_radial_room132 h)
  have ht := transverse_open132 (c:=c) (⟨0,by omega⟩ : Fin a) (⟨0,by omega⟩ : Fin b)
    (r:=expected a b c) (strict_screen_room132 h)
  apply (hr.and ht).mono
  rintro z ⟨hR,hT⟩ T i
  obtain ⟨hx,hy⟩ := coordinates_nonzero_of_radial132 z hR i
  rw [actual_contact_width_identity140, actual_pair_tangent_dimension_eq140 z i hx hy (hT i)]

/-- The sharper uniform bound, valid even when different labels have
different contact codimensions. -/
theorem actual_contact_width_add_contact_le140 (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (i : Fin r) (hx : xAt z i ≠ 0) (hy : yAt z i ≠ 0) :
    actualContactWidth140 z T i + finrank ℂ (ProjectedContact133 z T i) ≤ a+b-2 := by
  have hJ : finrank ℂ (ProjectedContact133 z T i) ≤
      finrank ℂ ↥(actualPairTangent140 z i ⊓ jointProjectedContact133 z T) := by
    apply Submodule.finrank_mono (le_inf (projected_contact_le_pair_tangent140 z T i) _)
    exact le_iSup (ProjectedContact133 z T) i
  have hW := actual_contact_width_identity140 z T i
  have hT := actual_pair_tangent_dimension_le140 z i hx hy
  omega

/-- Uniform, same-mark cost for the exact outside incidence. The width
bound holds individually at every label; no equal-width substitution
is needed for the sum. -/
theorem actual_moving_incidence_uniform_width140 (w : Word133 r a b c)
    (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (hcover : Set.range out = (Set.range s)ᶜ)
    (hz : ContactWordPoint133 w z) (ht : IsConormal133 z T)
    (hm : ∀ x, Gale.rankC ((actualRelationMatrix134 w s out).map (eval x)) ≤
      Gale.rankC ((actualRelationMatrix134 w s out).map (eval z)))
    (C : Matrix (Fin N) (Fin ρ) ℂ) (A : Matrix (Fin k) (Fin ρ) ℂ)
    (hEq : ∀ e, (∑ i, C i e • outsideRadial133 z out i) -
      (∑ l, A l e • selectedLift133 w z s l) ∈ OutsideSelectedRadials133 z s)
    (hrad : LinearIndependent ℂ (fun l => radial (xAt z l) (yAt z l))) :
    (finrank ℂ (outsideIncidence134 z T out C)) +
      (∑ l, finrank ℂ (ProjectedContact133 z T (s l))) ≤ k*(a+b-2) := by
  have hbase := actual_moving_incidence_bound134 w z T s out hcover hz ht hm C A hEq
  simp_rw [selected_tangent_flag_width140] at hbase
  calc
    _ ≤ (∑ l, actualContactWidth140 z T (s l)) +
        (∑ l, finrank ℂ (ProjectedContact133 z T (s l))) := Nat.add_le_add_right hbase _
    _ = (∑ l, (actualContactWidth140 z T (s l) +
        finrank ℂ (ProjectedContact133 z T (s l)))) := Finset.sum_add_distrib.symm
    _ ≤ ∑ _ : Fin k, (a+b-2) := by
      apply Finset.sum_le_sum
      intro l _
      obtain ⟨hx,hy⟩ := coordinates_nonzero_of_radial132 z hrad (s l)
      exact actual_contact_width_add_contact_le140 z T (s l) hx hy
    _ = _ := by simp

#print axioms selected_tangent_flag_width140
#print axioms actual_contact_width_identity140
#print axioms strict_actual_contact_flag_open140
#print axioms actual_contact_width_add_contact_le140
#print axioms actual_moving_incidence_uniform_width140
end
end RectangularH3.FortyEight.Mixed
