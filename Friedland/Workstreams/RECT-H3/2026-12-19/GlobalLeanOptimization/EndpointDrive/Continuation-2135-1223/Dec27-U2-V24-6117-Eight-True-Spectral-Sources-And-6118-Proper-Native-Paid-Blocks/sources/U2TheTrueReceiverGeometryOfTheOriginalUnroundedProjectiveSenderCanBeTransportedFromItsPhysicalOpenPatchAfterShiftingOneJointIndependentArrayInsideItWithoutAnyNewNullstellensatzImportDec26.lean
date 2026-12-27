import U2OneActualComplexReceiverPickingAllItsFiniteCoordinatesSimultaneouslyOverTheExactFiniteOriginalMarkedDataUsesOnlyTranscendenceBasisAndElementaryPolynomialRootsDec26
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
namespace RectangularH3.Backwards107.YearEnd
open MvPolynomial Set Filter
open scoped Topology
noncomputable section
/-- The original coefficients are fixed; independent coordinates can be
affinely moved by constants in that same field, with nonzero scale. -/
theorem u2_the_original_independent_marked_coordinates_remain_independent_after_a_literal_invertible_field_affine_dilation_dec26
    {K L I:Type*}[Field K][Field L][Algebra K L](z:I→L)(hz:AlgebraicIndependent K z)
    (o:I→K)(q:K)(nq:q≠0):AlgebraicIndependent K (fun i=>algebraMap K L (o i)+algebraMap K L q*z i):=by
  classical
  let T:MvPolynomial I K→ₐ[K]MvPolynomial I K:=aeval fun i=>C (o i)+C q*X i
  let V:MvPolynomial I K→ₐ[K]MvPolynomial I K:=aeval fun i=>C q⁻¹*(X i-C (o i))
  have inv:V.comp T=AlgHom.id K (MvPolynomial I K):=by
    ext i
    simp [T,V,←mul_assoc,←map_mul,mul_inv_cancel₀ nq]
  have tI:Function.Injective T:=by
    intro f g eq
    have v:=congrArg V eq
    change (V.comp T) f=(V.comp T) g at v
    simpa only [inv,AlgHom.id_apply] using v
  have co:(aeval z).comp T=aeval (fun i=>algebraMap K L (o i)+algebraMap K L q*z i):=by
    ext i
    simp [T]
  apply algebraicIndependent_iff_injective_aeval.mpr
  rw [←co]
  exact (algebraicIndependent_iff_injective_aeval.mp hz).comp tI
/-- A nonempty *Euclidean* open patch alone need not be dense. Instead
we build one independent marked array actually inside that patch. The
larger coefficient field contains the original finite data and a chosen
patch centre; a later automorphism fixing it fixes all original constants.
No automorphism is required to preserve the Euclidean norm. -/
theorem u2_a_true_physical_nonempty_open_patch_contains_one_jointly_independent_original_mark_array_over_a_field_containing_all_prescribed_marked_data_dec26
    (orig:Finset ℂ){n:ℕ}{U:Set (Fin n→ℂ)}(op:IsOpen U)(non:U.Nonempty):
    ∃F:IntermediateField ℚ ℂ,(∀x∈orig,x∈F) ∧ ∃y∈U,AlgebraicIndependent F y:=by
  classical
  obtain ⟨o,ho⟩:=non
  let data:=orig∪Finset.univ.image o
  let F:=IntermediateField.adjoin ℚ (data:Set ℂ)
  have mem(i:Fin n):o i∈F:=IntermediateField.subset_adjoin ℚ _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  obtain ⟨z,hz⟩:=u2_at_the_same_fixed_actual_finite_complex_marked_data_arbitrarily_many_receiver_coordinates_can_be_selected_simultaneously_algebraically_independent_dec26 data n
  let y(k:ℕ)(i:Fin n):ℂ:=o i+(1/((k:ℂ)+1))*z i
  have tend: Tendsto y atTop (𝓝 o):=by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [y,zero_mul,add_zero] using (tendsto_const_nhds (x:=o i)).add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℂ)).mul (tendsto_const_nhds (x:=z i)))
  obtain ⟨k,hy⟩:=(tend.eventually (op.mem_nhds ho)).exists
  refine ⟨F,fun x hx=>IntermediateField.subset_adjoin ℚ _ (Finset.mem_union_left _ hx),y k,hy,?_⟩
  have den:(k:F)+1≠0:=by exact_mod_cast Nat.succ_ne_zero k
  have ind:=u2_the_original_independent_marked_coordinates_remain_independent_after_a_literal_invertible_field_affine_dilation_dec26 z hz (fun i=>(⟨o i,mem i⟩:F)) (1/((k:F)+1)) (one_div_ne_zero den)
  simpa only [y,map_div₀,map_one,map_add,map_natCast] using ind
end
end RectangularH3.Backwards107.YearEnd
