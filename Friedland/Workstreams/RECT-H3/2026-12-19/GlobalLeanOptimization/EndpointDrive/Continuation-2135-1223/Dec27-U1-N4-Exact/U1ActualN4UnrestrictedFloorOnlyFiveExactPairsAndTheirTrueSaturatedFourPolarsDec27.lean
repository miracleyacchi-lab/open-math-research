import U1OriginalFloorFourColumnRelationDec27
import U1OriginalPhysicalFourColumnPolarChargeDec27
import U1N4ExactTwentySixFourColumnCornersAndFiveEqualityCasesDec27
import U2EachActualOwnerCostsAtMostTheOriginalAPlusBMinusTwoOnTheSharedMarkAnnihilatorEvenAtDegenerateFiniteFieldMarksDec26R5
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.Gale RectangularH3.Gale.RawArbitraryFieldDimensionDec26 Module LinearMap
open scoped BigOperators
noncomputable section
private theorem floorCorner {k m p v l:ℕ}(hk:0<k)
 (lo:l*k≤v*(k*m+p))(hi:v*(k*m+p)<(l+1)*k):v*m+p*v/k=l:=by
 have eq:v*(k*m+p)=k*(v*m)+p*v:=by ring
 have z:=Nat.div_eq_of_lt_le lo hi
 rw[eq,Nat.mul_add_div hk] at z
 exact z

private theorem cornerInvoice {K:Type*}[Field K]{k m p v l:ℕ}(hk:0<k)
 (e:Fin (k*m+p)↪Fin 133)(G:Fin k→Fin (k*m+p)→K)(x y:Fin 133→Fin 16→K)
 (raw:RawFieldDirect2135 e G x y)(sup:M2FloorSupport2135 k m p G)
 (h:N4CornerPairDec27 k (k*m+p) v l):
 ∃(A:Fin l↪Fin (k*m+p))(S:Fin 4↪Fin (k*m+p)),(∀i j,A i≠S j) ∧
 (let F:=finrank K (full x y); let O:=∑i,finrank K (both x y (e (A i)))
  let C:=finrank K (↥(⨅j:Fin 4,both x y (e (S j)) : Submodule K (Bank K 16 16)))
  l*93≤O ∧ l*F≤O+l*30 ∧ 15≤C ∧ O+C≤v*F):=by
 classical
 obtain ⟨vk,a,b,c,d⟩:=h
 have l0:=floorCorner hk a b
 have l1:=floorCorner hk c d
 obtain ⟨A,S,dis,ear,w,nz,rel⟩:=n4_four_actual_tail_columns_across_three_new_rows_have_one_true_field_relation_dec27 G sup hk vk l0 l1
 have charge:=n4_one_true_four_column_relation_and_all_preceding_ordinary_owners_charge_the_same_prefix_dec27 e G x y raw (show v≤k by omega) A S dis ear w nz rel
 have joint:=the_exact_common_double_polar_bank_of_any_real_owner_set_costs_only_the_unselected_ordinary_points_after_the_two_marked_axis_quotients_dec26 (S.trans e) x y
 let C:Submodule K (Bank K 16 16):=⨅j:Fin 4,both x y (e (S j))
 change 144≤finrank K C+129 at joint
 have ow(i:Fin l):93≤finrank K (both x y (e (A i))):=by
   let f:Fin 1↪Fin 133:=⟨fun _=>e (A i),fun _ _ _=>Subsingleton.elim _ _⟩
   have t:=the_exact_common_double_polar_bank_of_any_real_owner_set_costs_only_the_unselected_ordinary_points_after_the_two_marked_axis_quotients_dec26 f x y
   change 225≤finrank K (↥(⨅ _j:Fin 1,both x y (e (A i)):Submodule K (Bank K 16 16)))+132 at t
   rw[iInf_const] at t;omega
 have lo(i:Fin l):finrank K (full x y)≤finrank K (both x y (e (A i)))+30:=
   each_actual_marked_raw_owner_costs_at_most_the_true_seam_inside_the_actual_global_rank_annihilator_dec26 (by decide) (by decide) x y (e (A i))
 have mass:l*93≤∑i,finrank K (both x y (e (A i))):=by
   simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using (Finset.sum_le_sum fun i (_:i∈(Finset.univ:Finset (Fin l)))=>ow i)
 have margin:l*finrank K (full x y)≤(∑i,finrank K (both x y (e (A i))))+l*30:=by
   simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib] using (Finset.sum_le_sum fun i (_:i∈(Finset.univ:Finset (Fin l)))=>lo i)
 exact ⟨A,S,dis,mass,margin,show 15≤finrank K C by omega,charge⟩

/-- On the same original mark array, the 31 arithmetically possible rows of
the original n4 Gale floor gate reduce to five and have a mandatory 16-row
saturation.  This narrows a historical gate, not an unconditional GridSpan. -/
theorem the_true_n4_raw_floor_on_all_fields_has_only_five_physical_periods_and_every_survivor_saturates_its_actual_four_owner_cut_dec27
 {K:Type*}[Field K]{k m p:ℕ}(hk:0<k)(pay:k*133≤(k*m+p)*101)
 (e:Fin (k*m+p)↪Fin 133)(G:Fin k→Fin (k*m+p)→K)(x y:Fin 133→Fin 16→K)
 (raw:RawFieldDirect2135 e G x y)(sup:M2FloorSupport2135 k m p G):
 N4ResidualFiveActualPairsDec27 k (k*m+p) ∧ finrank K (full x y)=123 ∧
 ∃(A:Fin 21↪Fin (k*m+p))(S:Fin 4↪Fin (k*m+p)), (∀i j,A i≠S j) ∧
 (∑i,finrank K (both x y (e (A i))))=1953 ∧
 finrank K (↥(⨅j:Fin 4,both x y (e (S j)) : Submodule K (Bank K 16 16)))=15:=by
 classical
 have bound:k*m+p≤133:=by simpa using Fintype.card_le_of_embedding e
 let n:=k*m+p
 let F:=finrank K (full x y)
 let O(i:Fin n):=finrank K (both x y (e i))
 have mass: (∑i,O i)≤k*F:=true_raw_original_field_imposes_its_actual_summed_owner_dimensions_inside_the_same_global_mark_annihilator_dec26 e G x y raw
 have unit(i:Fin n):93≤O i:=by
   let f:Fin 1↪Fin 133:=⟨fun _=>e i,fun _ _ _=>Subsingleton.elim _ _⟩
   have t:=the_exact_common_double_polar_bank_of_any_real_owner_set_costs_only_the_unselected_ordinary_points_after_the_two_marked_axis_quotients_dec26 f x y
   change 225≤finrank K (↥(⨅ _j:Fin 1,both x y (e i):Submodule K (Bank K 16 16)))+132 at t
   rw[iInf_const] at t;dsimp[O];omega
 have lo(i:Fin n):F≤O i+30:=each_actual_marked_raw_owner_costs_at_most_the_true_seam_inside_the_actual_global_rank_annihilator_dec26 (by decide) (by decide) x y (e i)
 have input:n*93≤∑i,O i:=by
   simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using (Finset.sum_le_sum fun i (_:i∈(Finset.univ:Finset (Fin n)))=>unit i)
 have margin:n*F≤(∑i,O i)+n*30:=by
   simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib] using (Finset.sum_le_sum fun i (_:i∈(Finset.univ:Finset (Fin n)))=>lo i)
 have rho:n*93≤k*123:=by
   by_cases small:F≤123
   · exact input.trans (mass.trans (Nat.mul_le_mul_left k small))
   · change k*133≤n*101 at pay
     have d:(n-k)+k=n:=by omega
     have split:n*F=(n-k)*F+k*F:=by rw[←Nat.add_mul,d]
     have cmp:=Nat.mul_le_mul_left (n-k) (show 123≤F by omega)
     have expand:n*123=(n-k)*123+k*123:=by rw[←Nat.add_mul,d]
     omega
 change (k*m+p)*93≤k*123 at rho
 rcases n4_exact_integer_alternative_for_nested_four_column_prefixes_dec27 hk bound (by omega) (by omega) with ⟨major,_⟩ | ⟨remaining,minor⟩
 · obtain ⟨A,S,_,base,extra,common,capped⟩:=cornerInvoice hk e G x y raw sup major
   exact False.elim ((n4_four_owner_bill_excludes_the_true_nineteen_row_prefix_dec27 base extra common) capped)
 · obtain ⟨A,S,dis,base,extra,common,capped⟩:=cornerInvoice hk e G x y raw sup minor
   obtain ⟨f,o,c,_⟩:=n4_four_owner_invoice_is_rigid_at_the_true_sixteen_row_prefix_dec27 base extra common capped
   exact ⟨remaining,f,A,S,dis,o,c⟩
#print axioms the_true_n4_raw_floor_on_all_fields_has_only_five_physical_periods_and_every_survivor_saturates_its_actual_four_owner_cut_dec27
end
end RectangularH3.Backwards107.YearEnd
