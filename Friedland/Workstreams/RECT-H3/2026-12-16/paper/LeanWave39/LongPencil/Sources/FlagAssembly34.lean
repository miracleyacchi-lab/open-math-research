import StarClip34
import FlagTelescope34
import FlagOwners34


/-! Realize the symmetric flag of quotient tangent sums by the labelled
    crossed-product spaces, and prove the omission property on the same
    marks. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {r a b c : ℕ}

def block34 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ) (I : Finset (Fin r)) :=
  ((stars31 u z I).map (radialSpan28 z).mkQ).map (wordSpanQ31 u z).mkQ

theorem block_empty34 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ) :
    block34 u z ∅ = ⊥ := by
  unfold block34
  rw [stars_empty31]
  apply bot_unique
  rintro _ ⟨x,hx,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

theorem block_rank34 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (I : Finset (Fin r)) :
    finrank ℂ (block34 u z I) + finrank ℂ (wordSpanQ31 u z) + finrank ℂ (radialSpan28 z) =
      finrank ℂ (stars31 u z I) := by
  have hs : wordSpace31 u z ≤ stars31 u z I := le_sup_left
  have h := quotient_above28 _ (wordSpanQ31 u z) (Submodule.map_mono (f:=(radialSpan28 z).mkQ) hs)
  unfold block34
  rw [h]
  exact quotient_above28 _ _ ((show radialSpan28 z ≤ wordSpace31 u z from le_sup_left).trans hs)

theorem block_flag34 (u : KernelWord31 r a b c) (hu : WordSym31 u)
    (ha : a ≤ r) (hb : b ≤ r) (x₀ : Fin a) (y₀ : Fin b) :
    Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      (∀ I i, block34 u z (insert i I) = block34 u z I ⊔
        (tangentQ31 z i).map (wordSpanQ31 u z).mkQ) ∧
      (∀ I i j, i ∉ I → j ∉ I → finrank ℂ (block34 u z (insert i I)) =
        finrank ℂ (block34 u z (insert j I))) ∧
      (∀ i, incident31 z {i} = LinearMap.range (pairMap28 (z ∘ Sum.inl) i)) ∧
      block34 u z Finset.univ = ⊤) := by
  apply ((crosses_full31 ha hb).and (star_uniform31 u hu)).mono
  rintro z ⟨hz,hg⟩
  have hi := incident_all34 z x₀ y₀ hz
  refine ⟨?_,?_,hi,?_⟩
  · intro I i
    unfold block34 tangentQ31
    rw [stars_insert31,hi,Submodule.map_sup,Submodule.map_sup]
  · intro I i j hx hy
    have h := (block_rank34 u z (insert i I)).trans ((hg I i j hx hy).trans
      (block_rank34 u z (insert j I)).symm)
    exact Nat.add_right_cancel (Nat.add_right_cancel h)
  · have he : stars31 u z Finset.univ = ⊤ := by
      apply hz
      intro i j
      exact Submodule.mem_sup_right ((incident_le31 z Finset.univ _).mp le_rfl
        i j (Or.inl (Finset.mem_univ _)))
    unfold block34
    rw [he,Submodule.map_top,LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _),
      Submodule.map_top,LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]

theorem omitted_word34 (u : KernelWord31 r a b c) (hu : WordKer31 u) (hc : 0 < c) :
    Contact.Generic (fun z => Omitted34 (wordSpanQ31 u z) (wordY31 u z)) := by
  classical
  apply Contact.generic_forall
  intro i
  let t : Fin 1 ↪ Fin r := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  let E := (Set.range t)ᶜ
  have he : Fintype.card E = r-1 := by
    unfold E
    rw [Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin,Fintype.card_fin]
  let out := ((Fintype.equivFinOfCardEq he).symm.toEmbedding).trans (Function.Embedding.subtype E)
  have hout : Set.range out = E := by
    ext j
    constructor
    · rintro ⟨k,rfl⟩
      exact ((Fintype.equivFinOfCardEq he).symm k).property
    · intro hj
      exact ⟨Fintype.equivFinOfCardEq he ⟨j,hj⟩,congrArg Subtype.val
        ((Fintype.equivFinOfCardEq he).symm_apply_apply ⟨j,hj⟩)⟩
  apply (z_marks29 t hc).mono
  intro z ht
  refine ⟨out,?_,?_⟩
  · intro j hj
    have h : out j ∈ E := by rw [← hout];exact Set.mem_range_self j
    exact h ⟨0,hj.symm⟩
  let U := Submodule.span ℂ (Set.range (wordY31 u z ∘ out))
  let S := U.comap (radialSpan28 z).mkQ
  have h₀ (l) (h : l ∉ Set.range t) : component28 z l (eval z ∘ u) ∈ S := by
    obtain ⟨j,rfl⟩ := (show l ∈ Set.range out by rw [hout];exact h)
    exact Submodule.mem_comap.mpr (Submodule.subset_span (Set.mem_range_self j))
  have h₁ := recover_omitted29 z t ht S (Submodule.le_comap_mkQ _ _) _ (hu z) h₀
  unfold wordSpanQ31
  rw [← word_span31]
  apply le_antisymm
  · exact Submodule.span_mono (Set.range_comp_subset_range _ _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact h₁ k

#print axioms block_empty34
#print axioms block_rank34
#print axioms block_flag34
#print axioms omitted_word34
end
end RectangularH3.FortyEight


/-! Pass the selected-owners bound and the cross profile to each
    intermediate term of the actual tangent flag. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {r a b c d p H M w K : ℕ}

def BatchData34 (S : SymmetricPlanes31 (expected a b c) a b c) (M : ℕ)
    (z : TripleMarks28 (expected a b c) a b c → ℂ) : Prop :=
  ∀ I : Finset (Fin (expected a b c)), I.card ≤ a →
    expected a b c + min (deficit a b c) (I.card*(L a b+1-I.card)) ≤
      finrank ℂ (crossSpace29 (z ∘ Sum.inl) (enumerate34 I)) ∧
    ∀ P : Submodule ℂ (PairQ31 z), (∀ i, S.fiber z (enumerate34 I i) ≤ P) →
      I.card * min M (b-I.card) + min (deficit a b c) (I.card*(L a b+1-I.card)) ≤
        finrank ℂ P + I.card*(L a b+1-I.card)

theorem batch_data34 (S : SymmetricPlanes31 (expected a b c) a b c)
    (hs : Strict a b c)
    (hg : Contact.Generic (fun z => ∀ i, M ≤ finrank ℂ (S.fiber z i))) :
    Contact.Generic (BatchData34 S M) := by
  unfold BatchData34
  apply Contact.generic_forall
  intro I
  by_cases hp : I.card ≤ a
  · have hb := hp.trans hs.ordered₁
    exact (batch_preimage34 S hs hp (by omega : I.card + min M (b-I.card) ≤ b)
      (enumerate34 I) (hg.mono fun _ hz j => (min_le_left _ _).trans (hz j))).mono
        (fun _ hz _ => hz)
  · exact hg.mono fun _ _ hi => (hp hi).elim

theorem local_cross34 (z : TripleMarks28 r a b c → ℂ) (t : Fin p ↪ Fin r)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (S P : Submodule ℂ (PairQ31 z)) (hP : P ≤ S)
    (hp : ∀ i, tangentQ31 z (t i) ⊓ S ≤ P)
    (hw : ∀ i, finrank ℂ ((tangentQ31 z i).map S.mkQ) = w) :
    finrank ℂ (crossSpace29 (z ∘ Sum.inl) t) ≤ finrank ℂ P+r + p*w := by
  let Q := radialSpan28 z
  let A := P.comap Q.mkQ
  have hA : Q ≤ A := Submodule.le_comap_mkQ _ _
  have he : A.map Q.mkQ = P := Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _) _
  have hQ : finrank ℂ Q = r := by
    unfold Q radialSpan28
    rw [finrank_span_eq_card hr,Fintype.card_fin]
  have ha := quotient_above28 A Q hA
  rw [he,hQ] at ha
  have hc (i) : finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) (t i))).map A.mkQ) = w := by
    rw [← quotient_twice31 _ A _ hA,he]
    have hi : tangentQ31 z (t i) ⊓ P = tangentQ31 z (t i) ⊓ S :=
      le_antisymm (inf_le_inf_left _ hP) (le_inf inf_le_left (hp i))
    have h₁ := quotient_cut31 P (tangentQ31 z (t i))
    have h₂ := quotient_cut31 S (tangentQ31 z (t i))
    rw [hi] at h₁
    change finrank ℂ ((tangentQ31 z (t i)).map P.mkQ) = w
    exact (Nat.add_right_cancel (h₁.trans h₂.symm)).trans (hw _)
  have h := cross_quotient29 (z ∘ Sum.inl) t A (fun i =>
    hA (Submodule.subset_span (Set.mem_range_self i)))
  simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← ha] at h
  exact h

theorem block_saturated34 (u : KernelWord31 (expected a b c) a b c)
    (hu : WordSym31 u) (z : TripleMarks28 (expected a b c) a b c → ℂ)
    (hI : ∀ i, incident31 z {i} = LinearMap.range (pairMap28 (z ∘ Sum.inl) i))
    (hd : BatchData34 (word_family31 u hu) M z)
    (I : Finset (Fin (expected a b c))) (hp : I.card ≤ a)
    (he : deficit a b c ≤ I.card*(L a b+1-I.card)) :
    block34 u z I = ⊤ := by
  have hall := saturate34 u z hI I he (hd I hp).1
  unfold block34
  rw [hall,Submodule.map_top,LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _),
    Submodule.map_top,LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]

theorem real_thickness34 (u : KernelWord31 (expected a b c) a b c)
    (hu : WordSym31 u) (z : TripleMarks28 (expected a b c) a b c → ℂ)
    (hI : ∀ i, incident31 z {i} = LinearMap.range (pairMap28 (z ∘ Sum.inl) i))
    (hd : BatchData34 (word_family31 u hu) M z)
    (hi : ∀ I i, block34 u z (insert i I) = block34 u z I ⊔
      (tangentQ31 z i).map (wordSpanQ31 u z).mkQ)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hw : ∀ i, finrank ℂ ((tangentQ31 z i).map (wordSpanQ31 u z).mkQ) = w)
    (hsum : M+w=L a b) (hK : K ≤ a) (hk : deficit a b c ≤ K*(L a b+1-K))
    (hs : ∀ p < K, d ≤ min M (b-p) ∨ d+p ≤ M+1) :
    ThickFlag34 (wordSpanQ31 u z) (tangentQ31 z) (block34 u z) d := by
  intro I htop
  have hsize : I.card < K := by
    by_contra! hh
    obtain ⟨J,hJ,he⟩ := Finset.exists_subset_card_eq hh
    have hj := block_saturated34 u hu z hI hd J (by omega) (by rwa [he])
    apply htop
    apply top_unique
    rw [← hj]
    apply Submodule.map_mono
    apply Submodule.map_mono
    apply sup_le_sup le_rfl
    apply (incident_le31 _ _ _).mpr
    exact fun x y h => (incident_le31 z I _).mp le_rfl _ _ (h.imp (fun h => hJ h) (fun h => hJ h))
  have ha := hsize.le.trans hK
  have hf : I.card*(L a b+1-I.card) < deficit a b c :=
    lt_of_not_ge (fun h => htop (block_saturated34 u hu z hI hd I ha h))
  let S := wordSpanQ31 u z
  let t := enumerate34 I
  let P := ⨆ i, (tangentQ31 z (t i) ⊓ S : Submodule ℂ (PairQ31 z))
  have hP : P ≤ S := iSup_le fun _ => inf_le_right
  have hp (i) : tangentQ31 z (t i) ⊓ S ≤ P := le_iSup (fun j => tangentQ31 z (t j) ⊓ S) i
  refine ⟨P,hP,?_,?_⟩
  · rcases hs I.card hsize with h|h
    · have ht := (hd I ha).2 P hp
      rw [min_eq_right hf.le] at ht
      exact (Nat.mul_le_mul_left I.card h).trans (Nat.le_of_add_le_add_right ht)
    · have ht := (hd I ha).1.trans (local_cross34 z t hr S P hP hp hw)
      rw [min_eq_right hf.le] at ht
      have hb := Nat.mul_le_mul_left I.card (show d+w ≤ L a b+1-I.card by omega)
      rw [Nat.mul_add] at hb
      rw [Nat.add_comm _ (expected a b c),Nat.add_assoc] at ht
      exact Nat.le_of_add_le_add_right (hb.trans (Nat.le_of_add_le_add_left ht))
  · intro D hD
    apply iSup_le
    intro j x hx
    have he := hi I (t j)
    rw [Finset.insert_eq_of_mem (show t j ∈ I from enumerate_mem34 _ _)] at he
    exact Submodule.mem_comap.mpr (sup_eq_left.mp he.symm (hD (t j) x hx))

#print axioms batch_data34
#print axioms local_cross34
#print axioms block_saturated34
#print axioms real_thickness34
end
end RectangularH3.FortyEight


/-! The charged contact-flag inequality on a simultaneous open of the
    actual Jacobian. In particular none of the equation ranks or smooth
    local-plane sections is supplied as an extra premise. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {r a b c d p H M w K : ℕ}

theorem pair_ranks34 (u : KernelWord31 (expected a b c) a b c)
    (z : TripleMarks28 (expected a b c) a b c → ℂ)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hd : finrank ℂ (wordSpace31 u z) = expected a b c+H) :
    finrank ℂ (wordSpanQ31 u z) = H ∧ finrank ℂ (PairQ31 z ⧸ wordSpanQ31 u z) =
      deficit a b c - H := by
  have hQ : finrank ℂ (radialSpan28 z) = expected a b c := by
    unfold radialSpan28
    rw [finrank_span_eq_card hr,Fintype.card_fin]
  have hS : finrank ℂ (wordSpanQ31 u z) = H := by
    have h := quotient_above28 (wordSpace31 u z) (radialSpan28 z) le_sup_left
    rw [hQ,hd] at h
    exact Nat.add_right_cancel (h.trans (Nat.add_comm _ _))
  have hA : finrank ℂ (Pair31 a b) = a*b := by
    unfold Pair31
    rw [finrank_pi_fintype]
    simp [Nat.mul_comm b a]
  have hV : finrank ℂ (PairQ31 z) + finrank ℂ (radialSpan28 z) =
    finrank ℂ (Pair31 a b) := Submodule.finrank_quotient_add_finrank _
  have hW : finrank ℂ (PairQ31 z ⧸ wordSpanQ31 u z) + finrank ℂ (wordSpanQ31 u z) =
      finrank ℂ (PairQ31 z) := Submodule.finrank_quotient_add_finrank _
  rw [hQ,hA] at hV
  rw [hS] at hW
  refine ⟨hS,?_⟩
  unfold deficit
  omega

theorem strict_flag34 (hs : Strict a b c) (hv : GenuineMax33 a b c H M)
    (h : WordWindow31 a b c H M) (hK : K ≤ a) (hk : deficit a b c ≤ K*(L a b+1-K))
    (hsel : ∀ p < K, d ≤ min M (b-p) ∨ d+p ≤ M+1) :
    c*H + d*(deficit a b c-H-(L a b-M)) < expected a b c*M + H*(L a b-M) := by
  let r := expected a b c
  let w := L a b-M
  obtain ⟨u,hu,hk',_,hg⟩ := hv
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  have hlabels := (hc.trans (strict_labels28 hs)).le
  have hr := expected_pos_lt_product hs
  obtain ⟨F,hF⟩ := word_equations31 u
  have hflag := block_flag34 u hu (hb.trans hlabels) hlabels ⟨0,by omega⟩ ⟨0,by omega⟩
  have hbatch := batch_data34 (word_family31 u hu) hs
    (M:=M) (hg.mono fun _ hz i => (hz.2.1 i).ge)
  obtain ⟨z,⟨⟨⟨⟨⟨⟨hz,hzF⟩,hzM⟩,hzflag⟩,hzbatch⟩,hzr⟩,hzo⟩⟩ :=
    ((((((hg.and hF).and (local_max34 F)).and hflag).and hbatch).and
      (lift_open28 (radial_independent28 hr.2.le))).and
      (omitted_word34 u hk' (by omega))).nonempty
  obtain ⟨hi,hsym,hI,hall⟩ := hzflag
  let S := wordSpanQ31 u z
  let T := tangentQ31 z
  let Y := wordY31 u z
  let U := block34 u z
  obtain ⟨hS,hD⟩ := pair_ranks34 u z hzr hz.1
  have hw (i) : finrank ℂ ((tangentQ31 z i).map (wordSpanQ31 u z).mkQ) = w :=
    (quotient_twice31 (radialSpan28 z) (wordSpace31 u z) _ le_sup_left).trans (hz.2.2 i)
  have hsum : M+w = L a b := by have := h.2.2.2.2.1;unfold w;omega
  have hth := real_thickness34 u hu z hI hzbatch hi hzr hw hsum hK hk hsel
  have hY (i) : Y i ∈ S := by
    unfold S wordSpanQ31
    rw [← word_span31]
    exact Submodule.subset_span (Set.mem_range_self i)
  let i : Fin r := ⟨0,hr.1⟩
  have ht := telescope34 S T Y hY hzo U hi hsym hth hall r ∅ i (by simp [r]) (by simp)
  have he : U ∅ = ⊥ := block_empty34 u z
  have hsingle : finrank ℂ (U (insert i ∅)) = w := by
    unfold U
    rw [hi,block_empty34,bot_sup_eq,hw]
  change finrank ℂ S = H at hS
  change finrank ℂ (PairQ31 z ⧸ S) = deficit a b c-H at hD
  rw [hsingle,he,finrank_bot,Finset.card_empty,Nat.zero_mul,Nat.sub_zero,Nat.sub_zero,hS,hD] at ht
  have hbase : finrank ℂ (layer34 S T Y ⊥) ≤ expected a b c*M := by
    apply (base_layer34 S T Y).trans
    change (∑ j, finrank ℂ (wordPlane31 u z j)) ≤ expected a b c*M
    simp [hz.2.1]
  have hlow : c*H < finrank ℂ (layer34 S T Y ⊤) :=
    layer_point34 u hk' F hF z hzF h.1 hS hzM
  exact (Nat.add_lt_add_right hlow _).trans_le
    (ht.trans (Nat.add_le_add_right hbase _))

theorem local_lower34 (hs : Strict a b c) (hv : GenuineMax33 a b c H M)
    (hp : p ≤ a) (hb : p+M ≤ b) (he : p*(L a b+1-p) ≤ deficit a b c) :
    p*M ≤ H := by
  obtain ⟨u,hu,_,_,hg⟩ := hv
  have hr := (hp.trans hs.ordered₁).trans (hs.ordered₂.trans (strict_labels28 hs)).le
  let t := Fin.castLEEmb hr
  have hx := batch_preimage34 (word_family31 u hu) hs hp hb t
    (hg.mono fun _ hz i => (hz.2.1 i).ge)
  obtain ⟨z,⟨hz,hi⟩,hh⟩ := ((hg.and (lift_open28 (radial_independent28
    (expected_pos_lt_product hs).2.le))).and hx).nonempty
  have h := hh.2 (wordSpanQ31 u z) (fun _ => inf_le_right)
  rw [(pair_ranks34 u z hi hz.1).1,min_eq_right he] at h
  exact Nat.le_of_add_le_add_right h

#print axioms pair_ranks34
#print axioms strict_flag34
#print axioms local_lower34
end
end RectangularH3.FortyEight

