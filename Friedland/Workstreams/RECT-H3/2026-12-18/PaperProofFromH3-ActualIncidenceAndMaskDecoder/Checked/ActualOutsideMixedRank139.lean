import ActualOutsideRank133

/-! Outside relations for a mixed batch: the selected radial labels and the selected lifts have distinct index types. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Module Submodule
open scoped BigOperators
noncomputable section
variable {r a b c k N u : ℕ}

private theorem quotient_above139 (S Q : Submodule ℂ (PairSpace a b)) (h : Q ≤ S) :
    finrank ℂ (S.map Q.mkQ) + finrank ℂ Q = finrank ℂ S := by
  have hd := (Q.mkQ.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,ker_mkQ,
    ← S.finrank_map_subtype_eq,Submodule.map_comap_subtype,inf_of_le_right h] at hd
  exact hd

def outsideMixedRelationSpace139 (W : Fin u → PairSpace a b) (z : Marks r a b c → ℂ)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) : Submodule ℂ (Fin N → ℂ) :=
  let U := OutsideSelectedRadials133 z s ⊔ span ℂ (Set.range (W))
  LinearMap.ker (U.mkQ.comp (Fintype.linearCombination ℂ (outsideRadial133 z out)))

private theorem outside_rank_count139 {r H ρ k N u sq uq qdim vs vu fr kd : ℕ}
    (hsize : H+ρ ≤ u) (hcount : r ≤ N+k) (hS : sq = r+H) (hQ : qdim=k)
    (hSel : u ≤ vu) (hU : vu+qdim=uq) (hSU : vs+uq=sq)
    (hRange : fr ≤ vs) (hF : fr+kd=N) : ρ≤kd := by
  omega

theorem outside_mixed_relation_rank139 (W : Fin u → PairSpace a b) (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (hcover : Set.range out = (Set.range s)ᶜ)
    (hmem : ∀ i, W i ∈ actualContactPreimage133 z T)
    (hrad : LinearIndependent ℂ (fun l => radial (xAt z l) (yAt z l)))
    (hi : LinearIndependent ℂ (fun l => (OutsideSelectedRadials133 z s).mkQ
      (W l)))
    {ρ : ℕ} (hsize : finrank ℂ (jointProjectedContact133 z T) + ρ ≤ u) :
    ρ ≤ finrank ℂ (outsideMixedRelationSpace139 W z s out) := by
  let S := actualContactPreimage133 z T
  let Q := OutsideSelectedRadials133 z s
  let U := Q ⊔ span ℂ (Set.range (W))
  have hS := actual_contact_preimage_dimension133 z T hrad
  have hQ : Q ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact all_radials_le_contact_preimage133 z T (subset_span (Set.mem_range_self (s i)))
  have hR (i : Fin N) : outsideRadial133 z out i ∈ S :=
    all_radials_le_contact_preimage133 z T (subset_span (Set.mem_range_self (out i)))
  have hX (i : Fin u) : W i ∈ S := hmem i
  have hu : U ≤ S := sup_le hQ (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hX i))
  have hq : finrank ℂ Q = k := by
    have hi' := hrad.comp s s.injective
    change finrank ℂ (span ℂ (Set.range ((fun l => radial (xAt z l) (yAt z l)) ∘ s))) = k
    rw [finrank_span_eq_card hi',Fintype.card_fin]
  have hcount : r ≤ N + k := by
    classical
    have ho (i : Fin N) : out i ∉ Set.range s := by
      have he : out i ∈ Set.range out := Set.mem_range_self i
      rwa [hcover] at he
    let f : Fin N ⊕ Fin k → Fin r := Sum.elim out s
    have hbij : Function.Bijective f := by
      constructor
      · rintro (i|i) (j|j) he
        · exact congrArg Sum.inl (out.injective he)
        · exact (ho i ⟨j,he.symm⟩).elim
        · exact (ho j ⟨i,he⟩).elim
        · exact congrArg Sum.inr (s.injective he)
      · intro i
        by_cases h : i ∈ Set.range s
        · obtain ⟨j,hj⟩ := h
          exact ⟨.inr j,hj⟩
        · have hi : i ∈ Set.range out := by rw [hcover]; exact h
          obtain ⟨j,hj⟩ := hi
          exact ⟨.inl j,hj⟩
    have hd := Fintype.card_congr (Equiv.ofBijective f hbij)
    simp only [Fintype.card_sum,Fintype.card_fin] at hd
    omega
  have hdim : u ≤ finrank ℂ (U.map Q.mkQ) := by
    have he : span ℂ (Set.range (fun i => Q.mkQ (W i))) ≤ U.map Q.mkQ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.mem_map.mpr ⟨W i,
        (show span ℂ (Set.range (W)) ≤ U from le_sup_right)
          (subset_span (Set.mem_range_self i)),rfl⟩
    have hi' : LinearIndependent ℂ (fun l => Q.mkQ (W l)) := hi
    have hh := Submodule.finrank_mono he
    rw [finrank_span_eq_card hi',Fintype.card_fin] at hh
    exact hh
  let F := U.mkQ.comp (Fintype.linearCombination ℂ (outsideRadial133 z out))
  have hf : LinearMap.range F ≤ S.map U.mkQ := by
    unfold F
    rw [LinearMap.range_comp,Fintype.range_linearCombination]
    exact Submodule.map_mono (span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hR i))
  have hs := quotient_above139 S U hu
  have hQU := quotient_above139 U Q le_sup_left
  have hbound := Submodule.finrank_mono hf
  have hdimF := F.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at hdimF
  change finrank ℂ S = _ at hS
  change ρ ≤ finrank ℂ (LinearMap.ker F)
  exact outside_rank_count139 hsize hcount hS hq hdim hQU hs hbound hdimF

theorem outside_mixed_relation_equation139 (W : Fin u → PairSpace a b) (z : Marks r a b c → ℂ)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) (v : Fin N → ℂ)
    (hv : v ∈ outsideMixedRelationSpace139 W z s out) :
    ∃ y : Fin u → ℂ, (∑ i, v i • outsideRadial133 z out i) -
      (∑ l, y l • W l) ∈ OutsideSelectedRadials133 z s := by
  let U := OutsideSelectedRadials133 z s ⊔ span ℂ (Set.range (W))
  have h : (∑ i, v i • outsideRadial133 z out i) ∈ U :=
    (Quotient.mk_eq_zero U).mp (LinearMap.mem_ker.mp hv)
  obtain ⟨u,hu,x,hx,he⟩ := mem_sup.mp h
  rw [← Fintype.range_linearCombination] at hx
  obtain ⟨y,rfl⟩ := hx
  refine ⟨y,?_⟩
  rw [←he,Fintype.linearCombination_apply,add_sub_cancel_right]
  exact hu

theorem actual_outside_mixed_independent_coefficients139 (W : Fin u → PairSpace a b) (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (hcover : Set.range out = (Set.range s)ᶜ)
    (hmem : ∀ i, W i ∈ actualContactPreimage133 z T)
    (hrad : LinearIndependent ℂ (fun l => radial (xAt z l) (yAt z l)))
    (hi : LinearIndependent ℂ (fun l => (OutsideSelectedRadials133 z s).mkQ
      (W l)))
    {ρ : ℕ} (hsize : finrank ℂ (jointProjectedContact133 z T) + ρ ≤ u) :
    ∃ C : Fin ρ → Fin N → ℂ, LinearIndependent ℂ C ∧
      ∃ A : Fin ρ → Fin u → ℂ, ∀ e, (∑ i, C e i • outsideRadial133 z out i) -
        (∑ l, A e l • W l) ∈ OutsideSelectedRadials133 z s := by
  classical
  obtain ⟨C,hiC⟩ := exists_linearIndependent_of_le_finrank
    (outside_mixed_relation_rank139 W z T s out hcover hmem hrad hi hsize)
  let U := outsideMixedRelationSpace139 W z s out
  have hE (e : Fin ρ) : ∃ A : Fin u → ℂ,
      (∑ i, (C e).val i • outsideRadial133 z out i) -
        (∑ l, A l • W l) ∈ OutsideSelectedRadials133 z s :=
    outside_mixed_relation_equation139 W z s out (C e).val (C e).property
  choose A hA using hE
  exact ⟨fun e => (C e).val,
    hiC.map' U.subtype (LinearMap.ker_eq_bot.mpr U.subtype_injective),A,hA⟩

#print axioms outside_mixed_relation_rank139
#print axioms actual_outside_mixed_independent_coefficients139
end
end RectangularH3.FortyEight.Mixed
