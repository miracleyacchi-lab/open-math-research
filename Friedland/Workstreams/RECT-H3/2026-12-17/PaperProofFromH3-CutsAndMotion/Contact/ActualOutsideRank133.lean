import ActualContactOpen133

/-! OLD_CODE_GROWTH §1 / RelationKernel28 on the actual common-contact
preimage S. The canonical outside coefficients are a full relation
space before any basis is chosen. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Module Submodule
open scoped BigOperators
noncomputable section
variable {r a b c k N : ℕ}

def jointProjectedContact133 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ) :
    Submodule ℂ (PairSpace a b ⧸ allRadials z) :=
  ⨆ i, ProjectedContact133 z T i

def actualContactPreimage133 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ) :
    Submodule ℂ (PairSpace a b) :=
  (jointProjectedContact133 z T).comap (allRadials z).mkQ

theorem all_radials_le_contact_preimage133 (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) : allRadials z ≤ actualContactPreimage133 z T := by
  intro v hv
  change (allRadials z).mkQ v ∈ jointProjectedContact133 z T
  have hker : v ∈ LinearMap.ker (allRadials z).mkQ := by rwa [ker_mkQ]
  rw [LinearMap.mem_ker.mp hker]
  exact zero_mem _

theorem word_in_contact_preimage133 (w : Word133 r a b c) (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (hz : ContactWordPoint133 w z) (ht : IsConormal133 z T)
    (i : Fin r) :
    actual z i (eval z ∘ w) ∈ actualContactPreimage133 z T := by
  change (allRadials z).mkQ (actual z i (eval z ∘ w)) ∈ jointProjectedContact133 z T
  exact (le_iSup (ProjectedContact133 z T) i) (hz.2 T ht i).1

private theorem quotient_above133 (S Q : Submodule ℂ (PairSpace a b)) (h : Q ≤ S) :
    finrank ℂ (S.map Q.mkQ) + finrank ℂ Q = finrank ℂ S := by
  have hd := (Q.mkQ.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,ker_mkQ,
    ← S.finrank_map_subtype_eq,Submodule.map_comap_subtype,inf_of_le_right h] at hd
  exact hd

theorem actual_contact_preimage_dimension133 (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ)
    (hrad : LinearIndependent ℂ (fun l => radial (xAt z l) (yAt z l))) :
    finrank ℂ (actualContactPreimage133 z T) =
      r + finrank ℂ (jointProjectedContact133 z T) := by
  have hd := quotient_above133 _ _ (all_radials_le_contact_preimage133 z T)
  have he : (actualContactPreimage133 z T).map (allRadials z).mkQ = jointProjectedContact133 z T :=
    Submodule.map_comap_eq_of_surjective (allRadials z).mkQ_surjective _
  have hR : finrank ℂ (allRadials z) = r := by
    unfold allRadials
    rw [finrank_span_eq_card hrad,Fintype.card_fin]
  rw [he,hR] at hd
  omega

abbrev outsideRadial133 (z : Marks r a b c → ℂ) (out : Fin N ↪ Fin r) (i : Fin N) :=
  radial (xAt z (out i)) (yAt z (out i))

abbrev OutsideSelectedRadials133 (z : Marks r a b c → ℂ) (s : Fin k ↪ Fin r) :=
  span ℂ (Set.range (fun i => radial (xAt z (s i)) (yAt z (s i))))

abbrev selectedLift133 (w : Word133 r a b c) (z : Marks r a b c → ℂ)
    (s : Fin k ↪ Fin r) (i : Fin k) := actual z (s i) (eval z ∘ w)

def outsideRelationSpace133 (w : Word133 r a b c) (z : Marks r a b c → ℂ)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) : Submodule ℂ (Fin N → ℂ) :=
  let U := OutsideSelectedRadials133 z s ⊔ span ℂ (Set.range (selectedLift133 w z s))
  LinearMap.ker (U.mkQ.comp (Fintype.linearCombination ℂ (outsideRadial133 z out)))

private theorem outside_rank_count133 {r H ρ k N sq uq qdim vs vu fr kd : ℕ}
    (hsize : H+ρ ≤ k) (hcount : r ≤ N+k) (hS : sq = r+H) (hQ : qdim=k)
    (hSel : k ≤ vu) (hU : vu+qdim=uq) (hSU : vs+uq=sq)
    (hRange : fr ≤ vs) (hF : fr+kd=N) : ρ≤kd := by
  omega

theorem outside_relation_rank133 (w : Word133 r a b c) (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (hcover : Set.range out = (Set.range s)ᶜ)
    (hz : ContactWordPoint133 w z) (ht : IsConormal133 z T)
    (hrad : LinearIndependent ℂ (fun l => radial (xAt z l) (yAt z l)))
    (hi : LinearIndependent ℂ (fun l => (OutsideSelectedRadials133 z s).mkQ
      (selectedLift133 w z s l)))
    {ρ : ℕ} (hsize : finrank ℂ (jointProjectedContact133 z T) + ρ ≤ k) :
    ρ ≤ finrank ℂ (outsideRelationSpace133 w z s out) := by
  let S := actualContactPreimage133 z T
  let Q := OutsideSelectedRadials133 z s
  let U := Q ⊔ span ℂ (Set.range (selectedLift133 w z s))
  have hS := actual_contact_preimage_dimension133 z T hrad
  have hQ : Q ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact all_radials_le_contact_preimage133 z T (subset_span (Set.mem_range_self (s i)))
  have hR (i : Fin N) : outsideRadial133 z out i ∈ S :=
    all_radials_le_contact_preimage133 z T (subset_span (Set.mem_range_self (out i)))
  have hX (i : Fin k) : selectedLift133 w z s i ∈ S :=
    word_in_contact_preimage133 w z T hz ht (s i)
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
  have hdim : k ≤ finrank ℂ (U.map Q.mkQ) := by
    have he : span ℂ (Set.range (fun i => Q.mkQ (selectedLift133 w z s i))) ≤ U.map Q.mkQ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.mem_map.mpr ⟨selectedLift133 w z s i,
        (show span ℂ (Set.range (selectedLift133 w z s)) ≤ U from le_sup_right)
          (subset_span (Set.mem_range_self i)),rfl⟩
    have hi' : LinearIndependent ℂ (fun l => Q.mkQ (selectedLift133 w z s l)) := hi
    have hh := Submodule.finrank_mono he
    rw [finrank_span_eq_card hi',Fintype.card_fin] at hh
    exact hh
  let F := U.mkQ.comp (Fintype.linearCombination ℂ (outsideRadial133 z out))
  have hf : LinearMap.range F ≤ S.map U.mkQ := by
    unfold F
    rw [LinearMap.range_comp,Fintype.range_linearCombination]
    exact Submodule.map_mono (span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hR i))
  have hs := quotient_above133 S U hu
  have hQU := quotient_above133 U Q le_sup_left
  have hbound := Submodule.finrank_mono hf
  have hdimF := F.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at hdimF
  change finrank ℂ S = _ at hS
  change ρ ≤ finrank ℂ (LinearMap.ker F)
  exact outside_rank_count133 hsize hcount hS hq hdim hQU hs hbound hdimF

theorem outside_relation_equation133 (w : Word133 r a b c) (z : Marks r a b c → ℂ)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) (v : Fin N → ℂ)
    (hv : v ∈ outsideRelationSpace133 w z s out) :
    ∃ y : Fin k → ℂ, (∑ i, v i • outsideRadial133 z out i) -
      (∑ l, y l • selectedLift133 w z s l) ∈ OutsideSelectedRadials133 z s := by
  let U := OutsideSelectedRadials133 z s ⊔ span ℂ (Set.range (selectedLift133 w z s))
  have h : (∑ i, v i • outsideRadial133 z out i) ∈ U :=
    (Quotient.mk_eq_zero U).mp (LinearMap.mem_ker.mp hv)
  obtain ⟨u,hu,x,hx,he⟩ := mem_sup.mp h
  rw [← Fintype.range_linearCombination] at hx
  obtain ⟨y,rfl⟩ := hx
  refine ⟨y,?_⟩
  rw [←he,Fintype.linearCombination_apply,add_sub_cancel_right]
  exact hu

theorem actual_outside_independent_coefficients133 (w : Word133 r a b c) (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (hcover : Set.range out = (Set.range s)ᶜ)
    (hz : ContactWordPoint133 w z) (ht : IsConormal133 z T)
    (hrad : LinearIndependent ℂ (fun l => radial (xAt z l) (yAt z l)))
    (hi : LinearIndependent ℂ (fun l => (OutsideSelectedRadials133 z s).mkQ
      (selectedLift133 w z s l)))
    {ρ : ℕ} (hsize : finrank ℂ (jointProjectedContact133 z T) + ρ ≤ k) :
    ∃ C : Fin ρ → Fin N → ℂ, LinearIndependent ℂ C ∧
      ∃ A : Fin ρ → Fin k → ℂ, ∀ e, (∑ i, C e i • outsideRadial133 z out i) -
        (∑ l, A e l • selectedLift133 w z s l) ∈ OutsideSelectedRadials133 z s := by
  classical
  obtain ⟨C,hiC⟩ := exists_linearIndependent_of_le_finrank
    (outside_relation_rank133 w z T s out hcover hz ht hrad hi hsize)
  let U := outsideRelationSpace133 w z s out
  have hE (e : Fin ρ) : ∃ A : Fin k → ℂ,
      (∑ i, (C e).val i • outsideRadial133 z out i) -
        (∑ l, A l • selectedLift133 w z s l) ∈ OutsideSelectedRadials133 z s :=
    outside_relation_equation133 w z s out (C e).val (C e).property
  choose A hA using hE
  exact ⟨fun e => (C e).val,
    hiC.map' U.subtype (LinearMap.ker_eq_bot.mpr U.subtype_injective),A,hA⟩

#print axioms actual_contact_preimage_dimension133
#print axioms outside_relation_rank133
#print axioms actual_outside_independent_coefficients133
end
end RectangularH3.FortyEight.Mixed
