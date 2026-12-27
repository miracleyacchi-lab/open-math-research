import U2TheActualFinalSharedCoefficientPencilFindsAnInjectiveGaleCorrectionOnEveryRemainingSenderDimensionWithoutAParameterCountDec26R2
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace RectangularH3.Gale
open Module LinearMap Submodule
noncomputable section
/-- Nested prefix step for the actual Ferrers order. Previous senders are
fixed, the new sender sees only the current original receiver prefix. Do NOT
reassign old coefficients. Quotienting by that already occupied image pays
only the *remaining* true dimension and invokes the accepted pencil theorem
once. The ambient prefix may have NO chosen norm. -/
theorem u2_append_one_later_true_sender_into_just_its_permitted_earlier_receiver_prefix_without_replacing_any_previous_gale_coefficient_dec27
 {G P Z Q:Type*}[AddCommGroup G][Module ℂ G][AddCommGroup P][Module ℂ P][FiniteDimensional ℂ P]
 [AddCommGroup Z][Module ℂ Z][FiniteDimensional ℂ Z][AddCommGroup Q][Module ℂ Q][FiniteDimensional ℂ Q]
 (prev:P→ₗ[ℂ]Q)(inject:Function.Injective prev)(A:G→ₗ[ℂ](Z→ₗ[ℂ]Q))
 (prefix:finrank ℂ P+finrank ℂ Z≤finrank ℂ Q)
 (fourteen:∀z:Z,z≠0→Function.Surjective (fun g:G=>A g z)):
 ∃g:G,Function.Injective (prev.coprod (A g)):=by
 classical
 let U:=range prev
 let O:=Q⧸U
 let e:O≃ₗ[ℂ](Fin (finrank ℂ O)→ℂ):=(Module.finBasis ℂ O).equivFun
 let B:G→ₗ[ℂ](Z→ₗ[ℂ](Fin (finrank ℂ O)→ℂ)):={
  toFun:=fun g=>e.toLinearMap.comp (U.mkQ.comp (A g))
  map_add':=by intro g h;ext z i;simp
  map_smul':=by intro c g;ext z i;simp }
 have budget:finrank ℂ Z≤finrank ℂ (Fin (finrank ℂ O)→ℂ):=by
  have dim:finrank ℂ O+finrank ℂ U=finrank ℂ Q:=U.finrank_quotient_add_finrank
  have eq:finrank ℂ U=finrank ℂ P:=finrank_range_of_inj inject
  simpa only [Module.finrank_pi,Fintype.card_fin] using (show finrank ℂ Z≤finrank ℂ O by omega)
 obtain ⟨g,trial⟩:=u2_the_original_linear_final_shared_coefficient_system_has_one_injective_choice_if_every_nonzero_sender_tuple_surjects_and_the_original_total_slot_dimension_fits_dec26 B budget
  (by
   intro z nz v
   obtain ⟨q,arr⟩:=U.mkQ_surjective (e.symm v)
   obtain ⟨g,hit⟩:=fourteen z nz q
   exact ⟨g,(by change e (U.mkQ (A g z))=v;rw [hit,arr,e.apply_symm_apply])⟩)
 refine ⟨g,?_⟩
 apply (LinearMap.ker_eq_bot).mp
 apply LinearMap.ker_eq_bot'.mpr
 rintro ⟨p,z⟩ cancel
 change prev p+A g z=0 at cancel
 have inOld:A g z∈U:=by
  rw [eq_neg_of_add_eq_zero_right cancel]
  exact U.neg_mem ⟨p,rfl⟩
 have kill:(B g) z=0:=by
  change e (U.mkQ (A g z))=0
  rw [show U.mkQ (A g z)=0 from (Submodule.Quotient.mk_eq_zero U).mpr inOld,map_zero]
 have zz:z=0:=trial (kill.trans (map_zero _).symm)
 have pp:p=0:=inject (by simpa only [zz,map_zero,add_zero] using cancel)
 exact Prod.ext pp zz
/-- The floor progression at every prefix j is cheaper than the true
receiver budget whenever the complete original (k,P) passes the two
rounding-free bills. This is a general statement, not the fixed 7-row table. -/
theorem u2_every_initial_segment_of_the_true_balanced_floor_period_has_the_required_sender_to_receiver_dimension_even_when_the_final_raw_profile_is_not_divisible_dec27
 {k j p t s:ℕ}(kp:0<k)(jle:j≤k)(pay:p*(s+t)≤k*s)(pk:p≤k):
 (p*j/k)*t≤(j-p*j/k)*s:=by
 have floor:(p*j/k)*k≤p*j:=Nat.div_mul_le_self _ _
 have bound:=Nat.mul_le_mul_right (s+t) floor
 have loss:=Nat.mul_le_mul_right j pay
 have total:k*((p*j/k)*(s+t))≤k*(j*s):=by nlinarith only [bound,loss]
 have lin:=Nat.le_of_mul_le_mul_left total kp
 have rooms:p*j/k≤j:=by
  apply Nat.le_of_mul_le_mul_right (c:=k) _ kp
  have uh:=Nat.mul_le_mul_right j pk
  nlinarith only [floor,uh]
 have diff: j-p*j/k + p*j/k=j:=Nat.sub_add_cancel rooms
 have sd:=congrArg (fun n:ℕ=>n*s) diff
 nlinarith only [lin,sd]
end
end RectangularH3.Gale
