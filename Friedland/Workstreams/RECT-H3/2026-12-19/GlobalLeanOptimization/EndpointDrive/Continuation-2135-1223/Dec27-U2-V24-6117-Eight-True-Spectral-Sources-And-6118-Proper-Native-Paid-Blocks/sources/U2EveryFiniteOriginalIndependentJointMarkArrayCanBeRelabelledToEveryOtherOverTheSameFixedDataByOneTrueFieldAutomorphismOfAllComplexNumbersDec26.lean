import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.SetTheory.Cardinal.Arithmetic
namespace RectangularH3.Gale
open Set Algebra MvPolynomial Cardinal
noncomputable section
/-- A single extension of the prescribed labelled transcendence-basis
bijection fixes the actual ground data and sends the coordinate arrays,
not merely their dimension. No continuity of a field automorphism is
asserted or needed. -/
theorem u2_the_true_ambient_field_can_be_automorphed_over_all_original_ground_data_while_transporting_every_chosen_label_of_one_transcendence_basis_to_the_prescribed_other_basis_dec26
    {K L I J:Type}[Field K][Field L][Algebra K L][IsAlgClosed L]
    {v:I→L}{w:J→L}(hv:IsTranscendenceBasis K v)(hw:IsTranscendenceBasis K w)(e:I≃J):
    ∃g:L≃ₐ[K]L,∀i,g (v i)=w (e i):=by
  classical
  let S:=Algebra.adjoin K (Set.range v)
  let T:=Algebra.adjoin K (Set.range w)
  letI sC:IsAlgClosure S L:={isAlgClosed:=inferInstance,isAlgebraic:=hv.isAlgebraic}
  letI tC:IsAlgClosure T L:={isAlgClosed:=inferInstance,isAlgebraic:=hw.isAlgebraic}
  let F:S≃ₐ[K]T:=(hv.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv K e)).trans hw.1.aevalEquiv
  let g:=IsAlgClosure.equivOfEquiv L L F.toRingEquiv
  have atpol (p:MvPolynomial I K):g (aeval v p)=aeval w (rename e p):=by
    have h:=IsAlgClosure.equivOfEquiv_algebraMap L L F.toRingEquiv (hv.1.aevalEquiv p)
    simpa only [g,F,AlgEquiv.trans_apply,AlgEquiv.coe_ringEquiv,AlgEquiv.symm_apply_apply,
      MvPolynomial.renameEquiv_apply,AlgebraicIndependent.algebraMap_aevalEquiv] using h
  have ground (x:K):g (algebraMap K L x)=algebraMap K L x:=by simpa using atpol (C x)
  exact ⟨AlgEquiv.ofRingEquiv ground,fun i=>by simpa using atpol (X i)⟩

theorem u2_all_same_finite_length_injective_original_labels_extend_to_one_bijection_of_their_actual_full_transcendence_basis_indices_dec26
    {I J:Type}{n:ℕ}(l:Fin n↪I)(r:Fin n↪J)(e:Nonempty (I≃J)):
    ∃f:I≃J,∀i,f (l i)=r i:=by
  classical
  let el:=Equiv.ofInjective l l.injective
  let f:(Set.range l)↪J:=el.symm.toEmbedding.trans r
  have ex:∃g:I≃J,∀x:Set.range l,g x=f x:=by
    cases fintypeOrInfinite I
    · exact Cardinal.extend_function_finite f e
    · apply Cardinal.extend_function_of_lt f _ e
      exact (Cardinal.mk_lt_aleph0 (α:=Set.range l)).trans_le (Cardinal.aleph0_le_mk I)
  obtain ⟨g,gg⟩:=ex
  exact ⟨g,fun i=>by simpa [f,el] using gg (el i)⟩

theorem u2_two_independent_physical_joint_mark_arrays_of_the_same_finite_length_lie_on_one_and_the_same_automorphism_orbit_over_the_given_original_ground_field_dec26
    {K L:Type}[Field K][Field L][Algebra K L][IsAlgClosed L]
    {n:ℕ}(v w:Fin n→L)(hv:AlgebraicIndependent K v)(hw:AlgebraicIndependent K w):
    ∃g:L≃ₐ[K]L,∀i,g (v i)=w i:=by
  classical
  obtain ⟨B,hvB,basisB⟩:=exists_isTranscendenceBasis_superset hv.to_subtype_range
  obtain ⟨C,hwC,basisC⟩:=exists_isTranscendenceBasis_superset hw.to_subtype_range
  let l:Fin n↪B:=⟨fun i=>⟨v i,hvB (Set.mem_range_self i)⟩,fun i j e=>hv.injective (congrArg Subtype.val e)⟩
  let r:Fin n↪C:=⟨fun i=>⟨w i,hwC (Set.mem_range_self i)⟩,fun i j e=>hw.injective (congrArg Subtype.val e)⟩
  have be:Nonempty (B≃C):=Cardinal.eq.mp (basisB.cardinalMk_eq basisC)
  obtain ⟨e,he⟩:=u2_all_same_finite_length_injective_original_labels_extend_to_one_bijection_of_their_actual_full_transcendence_basis_indices_dec26 l r be
  obtain ⟨g,hg⟩:=u2_the_true_ambient_field_can_be_automorphed_over_all_original_ground_data_while_transporting_every_chosen_label_of_one_transcendence_basis_to_the_prescribed_other_basis_dec26 basisB basisC e
  exact ⟨g,fun i=>by simpa only [he] using hg (l i)⟩
end
end RectangularH3.Gale
