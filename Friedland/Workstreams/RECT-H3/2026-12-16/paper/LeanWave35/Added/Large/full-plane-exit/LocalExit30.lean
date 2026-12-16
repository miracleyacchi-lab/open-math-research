import CrossProfile29
import RealizeProjected30
import JointPlanes30
import TransferCost30

/-! The numerical incidence test can now use local intersection M,
    even when d < M lifts at each selected label suffice. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r M N H ρ w n q₀ a₀ p d : ℕ} {scale Kmax : ℝ}

def ExitTest30 (a b c H N ρ M : ℕ) : Prop :=
  ∃ (w n q₀ a₀ : ℕ) (scale Kmax : ℝ),
    0 < ρ ∧ a+b ≤ w+M+2 ∧ q₀ ≤ deficit a b c / b ∧ a₀ ≤ a ∧
    0 < scale ∧ 0 ≤ Kmax ∧ 0 < B (n+1) q₀ a₀ ∧
    (∀ j : Fin b, (quota b (deficit a b c) j : ℝ) ≤ Kmax) ∧
    PointTest n b q₀ a₀ H N ρ scale Kmax ((H+ρ)*w : ℕ)

theorem no_costed_contacts30 (hs : Strict a b c)
    (out : Fin N ↪ Fin (expected a b c)) (t : Fin (H+ρ) → Fin (expected a b c))
    (ht : ∀ l, t l ∉ Set.range out)
    (hM : Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      ∀ i, M ≤ finrank ℂ (localPlane30 z i)))
    (hg : Contact.Generic (trueContacts28 a b c H ρ out t)) :
    ¬ ExitTest30 a b c H N ρ M := by
  rintro ⟨w,n,q₀,a₀,scale,Kmax,hρ,hw,hq,ha,hscale,hk,hB,hkq,htest⟩
  have hr := (expected_pos_lt_product hs).2.le
  obtain ⟨F,hstable,hpt⟩ := transfer_cost30 hr out t hg (true_cost_cap30 hr hw hM)
  obtain ⟨u,v,hst,ho⟩ := arbitrary_lifts28 hr out t ht F hstable (hpt.mono fun _ h => h.1)
  have hR (i) : sectionEq28 F (radialSection28 a b i) := by
    apply section_generic28 _ _
    apply ho.mono
    intro z hz
    rw [radial_value28]
    exact hz.2.1 i
  have hX (i) : sectionEq28 F (liftSection28 (t i) (u i) (v i)) :=
    section_generic28 _ _ (ho.mono (fun _ h => h.2.2.1 i))
  apply no_sections28 hs hρ out t ht u v F hR hX hq ha hscale hk hB hkq htest
  apply ((ho.and hpt).and (lift_symmetry28 (ρ := ρ) out _ hst)).mono
  rintro z ⟨⟨⟨hd,_,_,hi⟩,⟨_,hcost⟩⟩,hu⟩
  exact ⟨hd,hi,fun l => hcost (t l),hu⟩

def PlaneTest30 (a b c H M : ℕ) : Prop :=
  ∃ p d ρ : ℕ, p ≤ a ∧ p+d ≤ b ∧ d ≤ M ∧ H+ρ ≤ p*d ∧
    ExitTest30 a b c H (expected a b c-p) ρ M

theorem no_local_planes30 (hs : Strict a b c)
    (hd : Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      finrank ℂ (trueSpace28 z) = expected a b c + H))
    (hM : Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      ∀ i, M ≤ finrank ℂ (localPlane30 z i))) :
    ¬ PlaneTest30 a b c H M := by
  rintro ⟨p,d,ρ,hp,hb,hM',hsize,htest⟩
  have hr := hp.trans (hs.ordered₁.trans (hs.ordered₂.trans (strict_labels28 hs)).le)
  obtain ⟨t,out,ho⟩ := owner_partition28 hr
  obtain ⟨e⟩ : Nonempty (Fin (H+ρ) ↪ Fin p × Fin d) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_fin,Fintype.card_prod] using hsize)
  have ht (l) : t (e l).1 ∉ Set.range out := by
    change t (e l).1 ∈ (Set.range out)ᶜ
    rw [ho]
    exact Set.mem_range_self _
  refine no_costed_contacts30 hs out (fun l => t (e l).1) ht hM ?_ htest
  apply (hd.and (joint_local30 hs hp hb t out ho
    (hM.mono fun _ h i => hM'.trans (h i)))).mono
  rintro z ⟨hz,u,hu,hi⟩
  refine ⟨hz,fun l => component28 z (t (e l).1) (u (e l).1 (e l).2),?_,hi.comp e e.injective⟩
  exact fun l => ⟨in_tangent30 _ _ _,hu _ _⟩

#print axioms no_costed_contacts30
#print axioms no_local_planes30
end
end RectangularH3.FortyEight


/-! The excess of the geometric plane rank M over actual kernel
    motion rank m costs r(M-m) <= c(H-m). No transversality or
    independence of moving planes is used. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r p N H m M : ℕ}

private theorem plane_projection30 {U V : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : U →ₗ[ℂ] V) (h : ∀ u, T u = 0 → u = 0) :
    finrank ℂ U ≤ finrank ℂ V := by
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    exact fun u hu => h u (LinearMap.mem_ker.mp hu)
  exact LinearMap.finrank_le_finrank_of_injective hinj

set_option backward.isDefEq.respectTransparency false in
theorem plane_kernel_read30 (z : TripleMarks28 r a b c → ℂ)
    (t : Fin p ↪ Fin r) (out : Fin N ↪ Fin r) (ho : (Set.range t)ᶜ = Set.range out)
    (ht : LinearIndependent ℂ (zMark29 z ∘ t)) :
    finrank ℂ (LinearMap.ker (planeSum30 z)) ≤ ∑ j, finrank ℂ (motion29 z (out j)) := by
  let K : Submodule ℂ (PlaneProduct30 z) := LinearMap.ker (planeSum30 z)
  let f : K →ₗ[ℂ] (Fin N → QuotPair30 z) := LinearMap.pi fun j =>
    ((localPlane30 z (out j)).subtype.comp (LinearMap.proj (out j))).comp K.subtype
  have h (v : K) : ∀ j, f v j ∈ motion29 z (out j) := by
    obtain ⟨u,hu,he⟩ := realize_plane30 z v.val v.property
    exact fun j => ⟨_,⟨u,hu,rfl⟩,he _⟩
  let T : K →ₗ[ℂ] (∀ j, motion29 z (out j)) :=
    LinearMap.pi fun j => ((LinearMap.proj j).comp f).codRestrict _ (fun v => h v j)
  have hK : ∀ v : K, T v = 0 → v = 0 := by
    intro v hv
    obtain ⟨u,hu,he⟩ := realize_plane30 z v.val v.property
    have hout (l) (hl : l ∉ Set.range t) : component28 z l u ∈ radialSpan28 z := by
      obtain ⟨j,rfl⟩ := (show l ∈ Set.range out by rw [← ho];exact hl)
      apply (Submodule.Quotient.mk_eq_zero _).mp
      exact (he _).trans (congrArg Subtype.val (congrFun hv j))
    have hh := recover_omitted29 z t ht (radialSpan28 z) le_rfl u hu hout
    change v = 0
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact (he i).symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr (hh i))
  have hle := plane_projection30 (U := K) (V := ∀ j, motion29 z (out j)) T hK
  rwa [finrank_pi_fintype] at hle

theorem plane_image_charge30 (z : TripleMarks28 r a b c → ℂ)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hd : finrank ℂ (trueSpace28 z) = r+H) :
    finrank ℂ (LinearMap.range (planeSum30 z)) ≤ c*H := by
  let W := (trueSpace28 z).map (radialSpan28 z).mkQ
  have hW : finrank ℂ W = H := by
    have hR : finrank ℂ (radialSpan28 z) = r := by
      unfold radialSpan28
      rw [finrank_span_eq_card hr,Fintype.card_fin]
    have he := quotient_above28 (trueSpace28 z) (radialSpan28 z) le_sup_left
    unfold W
    omega
  let U : (Fin c → W) →ₗ[ℂ] (Fin c → QuotPair30 z) :=
    LinearMap.pi fun j => W.subtype.comp (LinearMap.proj j)
  have hi : LinearMap.range (planeSum30 z) ≤ LinearMap.range U := by
    rintro _ ⟨v,rfl⟩
    have h (j) : planeSum30 z v j ∈ W := by
      rw [plane_sum30]
      apply W.sum_mem
      intro i _
      have hle : localPlane30 z i ≤ W := Submodule.map_mono inf_le_right
      exact W.smul_mem _ (hle (v i).property)
    exact ⟨fun j => ⟨_,h j⟩,rfl⟩
  have h := (Submodule.finrank_mono hi).trans (LinearMap.finrank_range_le U)
  rw [finrank_pi_fintype] at h
  simpa [hW] using h

theorem plane_gap_charge30 (z : TripleMarks28 r a b c → ℂ)
    (t : Fin c ↪ Fin r) (out : Fin (r-c) ↪ Fin r) (ho : (Set.range t)ᶜ = Set.range out)
    (ht : LinearIndependent ℂ (zMark29 z ∘ t))
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hd : finrank ℂ (trueSpace28 z) = r+H)
    (hm : ∀ i, finrank ℂ (motion29 z i) = m)
    (hM : ∀ i, finrank ℂ (localPlane30 z i) = M) :
    r*M ≤ c*H + (r-c)*m := by
  have hK := plane_kernel_read30 z t out ho ht
  have hI := plane_image_charge30 z hr hd
  have hD := (planeSum30 z).finrank_range_add_finrank_ker
  rw [show finrank ℂ (PlaneProduct30 z) = r*M by
    unfold PlaneProduct30
    rw [finrank_pi_fintype]
    simp [hM]] at hD
  have hS : (∑ j, finrank ℂ (motion29 z (out j))) = (r-c)*m := by simp [hm]
  rw [hS] at hK
  exact hD.ge.trans (Nat.add_le_add hI hK)

#print axioms plane_kernel_read30
#print axioms plane_image_charge30
#print axioms plane_gap_charge30
end
end RectangularH3.FortyEight


/-! Integrated necessary inequalities for both true motion rank m and
    the larger tangent intersection M. The numerical exit is sufficient,
    not asserted to cover every triple. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r m M H : ℕ}

theorem cost_profile30 (hs : Strict a b c)
    (hd : Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      finrank ℂ (trueSpace28 z) = expected a b c + H))
    (hM : Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      ∀ i, M ≤ finrank ℂ (localPlane30 z i))) : CrossProfile29 a b c H M := by
  intro k hk
  let r := expected a b c
  have hb := hk.trans hs.ordered₁
  have hr := hb.trans (hs.ordered₂.trans (strict_labels28 hs)).le
  have hh := (expected_pos_lt_product hs).2.le
  let t := Fin.castLEEmb hr
  let q := min (r-k) ((a-k)*(b-k))
  have hcr := cross_rank29 (q := q) t hk hb (min_le_left _ _) (min_le_right _ _)
  have hcap := true_cost_cap30 (w := L a b-M) hh (by unfold L;omega) hM
  obtain ⟨z,⟨hz,hw⟩,hX⟩ := ((hd.and hcap).and (lift_open28 hcr)).nonempty
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i => fun _ => hw (t i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hsum
  have hbnd := hX.trans ((cross_quotient29 _ _ _ (true_radial28 z)).trans
    (Nat.add_le_add hz.le hsum))
  unfold q r at hbnd
  rw [cross_count29 hk hb hr hh (by have := hs.first;omega),Nat.add_assoc] at hbnd
  exact Nat.le_of_add_le_add_left hbnd

def FeasibleTriple30 (a b c H m M : ℕ) : Prop :=
  FeasiblePair29 a b c H m ∧ m ≤ M ∧ M ≤ H ∧ M+2 ≤ a+b ∧
  expected a b c*M ≤ c*H + (expected a b c-c)*m ∧ CrossProfile29 a b c H M

theorem full_plane_obstruction30 (hs : Strict a b c) (hf : ¬ SpanAt a b c) :
    ∃ H m M, FeasibleTriple30 a b c H m M ∧
      Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
        finrank ℂ (trueSpace28 z) = expected a b c + H ∧
          (∀ i, finrank ℂ (motion29 z i) = m) ∧
          (∀ i, finrank ℂ (localPlane30 z i) = M)) ∧
      ¬ PlaneTest30 a b c H M := by
  obtain ⟨H,m,hg,hd,_⟩ := motion_obstruction29 hs hf
  have hr := expected_pos_lt_product hs
  obtain ⟨M,hm,hMH,hb,hM⟩ := uniform_local30 hr.1 hr.2.le hd
  obtain ⟨t,out,htout⟩ := owner_partition28 (strict_labels28 hs).le
  have hout : (Set.range t)ᶜ = Set.range out := by rw [← htout,compl_compl]
  obtain ⟨z,⟨⟨⟨hz,hmz⟩,hMz⟩,hR⟩,ht⟩ :=
    (((hd.and hM).and (lift_open28 (radial_independent28 hr.2.le))).and
      (z_marks29 t le_rfl)).nonempty
  have hgap := plane_gap_charge30 z t out hout ht hR hz hmz hMz
  have hcap := hM.mono (fun _ h i => (h i).ge)
  have hdim := hd.mono (fun _ h => h.1)
  exact ⟨H,m,M,⟨hg,hm,hMH,hb,hgap,cost_profile30 hs hdim hcap⟩,
    (hd.and hM).mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩),
    no_local_planes30 hs hdim hcap⟩

theorem grid_of_full_planes30 (hs : Strict a b c)
    (tests : ∀ H m M, FeasibleTriple30 a b c H m M → PlaneTest30 a b c H M) :
    GridSpan a b c (expected a b c) := by
  apply grid_of_complex
  by_contra hf
  obtain ⟨H,m,M,hg,_,hn⟩ := full_plane_obstruction30 hs hf
  exact hn (tests H m M hg)

#print axioms cost_profile30
#print axioms full_plane_obstruction30
#print axioms grid_of_full_planes30
end
end RectangularH3.FortyEight
