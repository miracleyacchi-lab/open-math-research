import SymmetricPlanes31
import CrossProfile29
import WordMovement31

/-!
Sharp local dimension of an owner batch.  A p-by-p matrix of gauge
changes fixes its pair sum. Reading only the first velocities recovers
all p² entries, provided the p first marks are independent.  We do
not need a splitting or a transverse generic-position assumption.
-/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c p r : ℕ}

abbrev Velocity33 (a b p : ℕ) := Fin p → (Fin a → ℂ) × (Fin b → ℂ)

def batchSum33 (z : TripleMarks28 r a b c → ℂ) (t : Fin p ↪ Fin r) :
    Velocity33 a b p →ₗ[ℂ] Pair31 a b :=
  ∑ i, (pairMap28 (z ∘ Sum.inl) (t i)).comp (LinearMap.proj i)

def gauges33 (z : TripleMarks28 r a b c → ℂ) (t : Fin p ↪ Fin r) :
    (Fin p → Fin p → ℂ) →ₗ[ℂ] Velocity33 a b p where
  toFun q i := (∑ j, q i j • xMark28 z (t j), -(∑ j, q j i • yMark28 z (t j)))
  map_add' q q' := by
    funext i
    simp [add_smul,Finset.sum_add_distrib,add_comm]
  map_smul' x q := by
    funext i
    simp [mul_smul,Finset.smul_sum]

theorem gauges_injective33 (z : TripleMarks28 r a b c → ℂ) (t : Fin p ↪ Fin r)
    (hx : LinearIndependent ℂ (xMark28 z ∘ t)) : Function.Injective (gauges33 z t) := by
  intro u v h
  funext i j
  apply sub_eq_zero.mp
  have he : ∑ k, (u i k - v i k) • (xMark28 z ∘ t) k = 0 := by
    rw [show (fun k => (u i k - v i k) • (xMark28 z ∘ t) k) =
      fun k => u i k • xMark28 z (t k) - v i k • xMark28 z (t k) by
        funext k; exact sub_smul _ _ _,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congrArg Prod.fst (congrFun h i))
  exact Fintype.linearIndependent_iff.mp hx _ he j

theorem gauges_in_kernel33 (z : TripleMarks28 r a b c → ℂ) (t : Fin p ↪ Fin r) :
    LinearMap.range (gauges33 z t) ≤ LinearMap.ker (batchSum33 z t) := by
  rintro _ ⟨q,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext j k
  rw [batchSum33,LinearMap.sum_apply,Finset.sum_apply,Finset.sum_apply]
  change (∑ i, (yMark28 z (t i) j * (∑ h, q i h • xMark28 z (t h)) k +
    (-(∑ h, q h i • yMark28 z (t h))) j * xMark28 z (t i) k)) = 0
  simp only [Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,neg_mul,Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg,sub_eq_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem batch_bound33 (z : TripleMarks28 r a b c → ℂ) (t : Fin p ↪ Fin r)
    (hx : LinearIndependent ℂ (xMark28 z ∘ t)) :
    finrank ℂ (LinearMap.range (batchSum33 z t)) + p*p ≤ p*(a+b) := by
  have h := Submodule.finrank_mono (gauges_in_kernel33 z t)
  have h₀ := LinearMap.finrank_range_of_inj (f := gauges33 z t) (gauges_injective33 z t hx)
  have h₁ := (batchSum33 z t).finrank_range_add_finrank_ker
  have he : finrank ℂ (Fin p → Fin p → ℂ) = p*p := by
    rw [finrank_pi_fintype]
    simp
  have hv : finrank ℂ (Velocity33 a b p) = p*(a+b) := by
    unfold Velocity33
    rw [finrank_pi_fintype]
    simp [finrank_prod]
  rw [h₀,he] at h
  rw [hv] at h₁
  omega

theorem batch_contains33 (z : TripleMarks28 r a b c → ℂ) (t : Fin p ↪ Fin r) (i : Fin p) :
    LinearMap.range (pairMap28 (z ∘ Sum.inl) (t i)) ≤ LinearMap.range (batchSum33 z t) := by
  rintro _ ⟨v,rfl⟩
  refine ⟨Pi.single i v,?_⟩
  rw [batchSum33,LinearMap.sum_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

#print axioms gauges_injective33
#print axioms gauges_in_kernel33
#print axioms batch_bound33
#print axioms batch_contains33
end
end RectangularH3.FortyEight

/-!
A simultaneous lower bound beyond the individual cross profile.  If
p owners can supply d directions per mark outside just their p own
radials, then adding all remaining radials destroys at most the exact
cross overflow (f(p)-E)_+, rather than all r-p possible dimensions.
-/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r H M p d N : ℕ}

theorem selected_cross34 (S : SymmetricPlanes31 r a b c)
    (t : Fin p ↪ Fin r) (out : Fin N ↪ Fin r)
    (ho : (Set.range out)ᶜ = Set.range t)
    (z : TripleMarks28 r a b c → ℂ)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hg : symJoint31 S d out t z)
    (P : Submodule ℂ (PairQ31 z)) (hP : ∀ i, S.fiber z (t i) ≤ P) :
    p*d+p ≤ finrank ℂ (P.comap (radialSpan28 z).mkQ ⊓ LinearMap.range (batchSum33 z t) :
      Submodule ℂ (Pair31 a b)) := by
  let C := P.comap (radialSpan28 z).mkQ ⊓ LinearMap.range (batchSum33 z t)
  let R := selectedRadials28 out (z ∘ Sum.inl)
  have he : R = Submodule.span ℂ (Set.range (Radial25 (z ∘ Sum.inl) ∘ t)) := by
    unfold R selectedRadials28
    rw [ho,Set.range_comp]
  have hR : finrank ℂ R = p := by
    rw [he,finrank_span_eq_card (hr.comp t t.injective),Fintype.card_fin]
  have hle : R ≤ C := by
    rw [he]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨(Submodule.le_comap_mkQ _ _) (Submodule.subset_span (Set.mem_range_self (t i))),
      batch_contains33 z t i (pair_radial28 _ _)⟩
  obtain ⟨u,hu,hi⟩ := hg
  let Y := fun l : Fin p × Fin d => component28 z (t l.1) (u l.1 l.2)
  have hsel : Submodule.span ℂ (Set.range (R.mkQ ∘ Y)) ≤ C.map R.mkQ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨Submodule.mem_comap.mpr (hP i ⟨⟨_,in_tangent30 _ _ _,rfl⟩,⟨_,hu i j,rfl⟩⟩),
      batch_contains33 z t i (in_tangent30 _ _ _)⟩,rfl⟩
  have h₁ := Submodule.finrank_mono hsel
  have hi' : LinearIndependent ℂ (R.mkQ ∘ Y) := hi
  rw [finrank_span_eq_card hi',Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h₁
  have he' := quotient_above28 C R hle
  rw [hR] at he'
  exact (Nat.add_le_add_right h₁ _).trans he'.le

theorem outside34 (t : Fin p ↪ Fin r) :
    ∃ out : Fin (r-p) ↪ Fin r, (Set.range out)ᶜ = Set.range t := by
  classical
  let D := (Set.range t)ᶜ
  have he : Fintype.card D = r-p := by
    unfold D
    rw [Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq he).symm
  let out := e.toEmbedding.trans (⟨Subtype.val,Subtype.val_injective⟩ : D ↪ Fin r)
  refine ⟨out,?_⟩
  have hf : Set.range out = D := by
    ext u
    constructor
    · rintro ⟨j,rfl⟩
      exact (e j).property
    · intro hu
      obtain ⟨j,hj⟩ := e.surjective ⟨u,hu⟩
      exact ⟨j,congrArg Subtype.val hj⟩
  rw [hf]
  exact compl_compl _

private theorem rank_owner34 {n X B D G A T F Q R : ℕ}
    (h₁ : n + X ≤ B) (h₂ : G + n = A)
    (h₃ : B + D = A + T) (h₄ : F + Q ≤ D)
    (h₅ : T + Q*Q ≤ R + Q*Q + Q) : F+X ≤ G+R := by
  omega

theorem batch_preimage34 (S : SymmetricPlanes31 (expected a b c) a b c)
    (hs : Strict a b c) (hp : p ≤ a) (hb : p+d ≤ b)
    (t : Fin p ↪ Fin (expected a b c))
    (hg : Contact.Generic (fun z => ∀ i, d ≤ finrank ℂ (S.fiber z i))) :
    Contact.Generic (fun z =>
      expected a b c + min (deficit a b c) (p*(L a b+1-p)) ≤
        finrank ℂ (crossSpace29 (z ∘ Sum.inl) t) ∧
      ∀ P : Submodule ℂ (PairQ31 z), (∀ i, S.fiber z (t i) ≤ P) →
      p*d + min (deficit a b c) (p*(L a b+1-p)) ≤ finrank ℂ P+p*(L a b+1-p)) := by
  let r := expected a b c
  have ha := hs.first
  have hb' := hp.trans hs.ordered₁
  have hr := hb'.trans (hs.ordered₂.trans (strict_labels28 hs)).le
  have hh := (expected_pos_lt_product hs).2.le
  obtain ⟨out,ho⟩ := outside34 t
  let q := min (r-p) ((a-p)*(b-p))
  have hX := cross_rank29 (q:=q) t hp hb' (min_le_left _ _) (min_le_right _ _)
  apply ((((sym_joint31 S hs hp hb t out ho hg).and (owner_marks28 t hp hb')).and
    (lift_open28 (radial_independent28 hh))).and (lift_open28 hX)).mono
  rintro z ⟨⟨⟨hg',hx,_⟩,hi⟩,hcross⟩
  unfold q r at hcross
  rw [cross_count29 hp hb' hr hh (by omega)] at hcross
  refine ⟨hcross,?_⟩
  intro P hP
  let T := LinearMap.range (batchSum33 z t)
  let Q := radialSpan28 z
  let A := P.comap Q.mkQ
  have hA : Q ≤ A := Submodule.le_comap_mkQ _ _
  have hrank : finrank ℂ P + expected a b c = finrank ℂ A := by
    have hQ : finrank ℂ Q = expected a b c := by
      unfold Q radialSpan28
      rw [finrank_span_eq_card hi,Fintype.card_fin]
    have h := quotient_above28 A Q hA
    unfold A at h
    rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _),hQ] at h
    exact h
  have hB := batch_bound33 z t hx
  have hC := selected_cross34 S t out ho z hi hg' P hP
  have hm := Submodule.finrank_sup_add_finrank_inf_eq A T
  have hsub : crossSpace29 (z ∘ Sum.inl) t ≤ A ⊔ T :=
    sup_le_sup hA (iSup_le (batch_contains33 z t))
  have h := hcross.trans (Submodule.finrank_mono hsub)
  have he : p*(a+b) = p*(L a b+1-p)+p*p+p := by
    rw [← Nat.mul_add,← Nat.mul_succ,Nat.succ_eq_add_one,show L a b+1-p+p+1 = a+b by unfold L;omega]
  rw [he] at hB
  change p*d+p ≤ finrank ℂ (A ⊓ T : Submodule ℂ (Pair31 a b)) at hC
  change finrank ℂ T+p*p ≤ _ at hB
  exact rank_owner34 h hrank hm hC hB

#print axioms selected_cross34
#print axioms batch_preimage34
end
end RectangularH3.FortyEight
