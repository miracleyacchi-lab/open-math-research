import ActualHessian38
import JointFlag36
import HessianRatio38

/-! A forced Hessian radical on an actual simultaneous maximum. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r H M q : ℕ}

theorem support_dimension38 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (i : Fin r) (ht : M≤L a b) (ha : 4≤a)
    (h : finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map
      (wordSpace31 u z).mkQ) = L a b-M) :
    finrank ℂ (LinearMap.range (localHessian38 u z i)) +
      finrank ℂ (LinearMap.ker (localHessian38 u z i)) = M+2 := by
  let Q := wordSpace31 u z
  let A := Q.mkQ.comp (arm38 z i)
  have he : LinearMap.range A =
      (LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map Q.mkQ := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨_,in_tangent30 z i (packLocal30 r c x),rfl⟩
    · rintro _ ⟨_,⟨⟨x,y⟩,rfl⟩,rfl⟩
      exact ⟨Sum.elim x y,rfl⟩
  have hk : LinearMap.ker A = support38 u z i := by
    ext x
    change A x = 0 ↔ arm38 z i x ∈ Q
    exact Submodule.Quotient.mk_eq_zero Q
  have h₀ := A.finrank_range_add_finrank_ker
  have h₁ : finrank ℂ (LinearMap.range A) = L a b-M := by rw [he];exact h
  rw [hk,h₁,finrank_pi,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h₀
  rw [LinearMap.finrank_range_add_finrank_ker]
  unfold L at ht h₀
  omega

def outsideRank38 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (I : Finset (Fin r)) :=
  ∑ i : ↥I, finrank ℂ (LinearMap.range (localHessian38 u z i.val))

theorem cheap_label38 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (I : Finset (Fin r)) {d e : ℕ} (h : d*outsideRank38 u z I < e*(I.card*M)) :
    ∃ i : ↥I, d*finrank ℂ (LinearMap.range (localHessian38 u z i.val)) < e*M := by
  by_contra! hn
  have h₀ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hn i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul,
    ← Finset.mul_sum] at h₀
  unfold outsideRank38 at h
  linarith only [h,h₀]

theorem true_rank_charge38 (hs : Strict a b c) (hf : ¬ SpanAt a b c)
    (hv : JointGenuine36 a b c H M) :
    ∃ u : KernelWord31 (expected a b c) a b c, WordSym31 u ∧ WordKer31 u ∧
      WordMax32 (expected a b c) a b c H ∧ Contact.Generic (fun z =>
        finrank ℂ (wordSpace31 u z) = expected a b c+H ∧
        (∀ i, finrank ℂ (wordPlane31 u z i) = M) ∧
        (∀ i, finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map
          (wordSpace31 u z).mkQ) = L a b-M) ∧
        ∃ I : Finset (Fin (expected a b c)), I.card = expected a b c-H ∧
          expected a b c*(a+b+c-2)+c*H+outsideRank38 u z I <
            a*b*c+(expected a b c*M+H*(L a b-M))) := by
  classical
  let r := expected a b c
  let w := L a b-M
  obtain ⟨u,J,hu,hk',hmax,hj,hg,hjoint⟩ := hv
  have ha := hs.first
  have hb := hs.ordered₁
  have hr := expected_pos_lt_product hs
  obtain ⟨F,hF⟩ := word_equations31 u
  let x : Fin a := ⟨0,by omega⟩
  let y : Fin b := ⟨0,by omega⟩
  have hT := Contact.generic_forall (fun i => transverse28 i x y (projected_room28 hs))
  have h₀ := (((hg.and hF).and (local_max34 F)).and
    (lift_open28 (radial_independent28 hr.2.le)))
  refine ⟨u,hu,hk',hmax,?_⟩
  apply (h₀.and (((lift_open28 hT).and (max_rank28 (jac28 r a b c))).and hjoint)).mono
  rintro z ⟨⟨⟨⟨hz,hzF⟩,hzM⟩,hzr⟩,⟨hzT,hzJac⟩,hzj⟩
  let S := wordSpanQ31 u z
  let T := tangentQ31 z
  let Y := wordY31 u z
  have hS := (pair_ranks34 u z hzr hz.1).1
  have hw (i) : finrank ℂ (localSpace38 u z i) = w :=
    (quotient_twice31 (radialSpan28 z) (wordSpace31 u z) _ le_sup_left).trans (hz.2.2 i)
  obtain ⟨κ,t,ht,hb',hi⟩ := exists_linearIndependent' ℂ Y
  let _ : Fintype κ := Fintype.ofInjective t ht
  have he : Submodule.span ℂ (Set.range (Y ∘ t)) = S := hb'.trans (word_span31 u z)
  have hk : Fintype.card κ = H := (finrank_span_eq_card hi).symm.trans
    ((congrArg (fun P : Submodule ℂ (PairQ31 z) => finrank ℂ P) he).trans hS)
  let I := (Finset.univ.image t)ᶜ
  have hI : I.card = r-H := by
    unfold I
    rw [Finset.card_compl,Finset.card_image_of_injective _ ht,Finset.card_univ,hk,Fintype.card_fin]
  have htest := outside_charge38 u z F hF hzF hzM t he I (fun j hj =>
    (Finset.mem_compl.mp hj) (Finset.mem_image_of_mem t (Finset.mem_univ j)))
  have hrank : outsideRank38 u z I + finrank ℂ (layer34 S T Y ⊤) ≤ r*M+H*w := by
    apply htest.trans
    simp [hz.2.1,hw,hk,r]
  have hcharge := layer_charge36 u hk' hmax hj z hzr hzJac hzj hz.1 hzT
    (by omega) F hF hzF hS hzM
  have hne : jacImage28 z ≠ ⊤ := by
    intro h
    exact hf (actual_surjective28.mpr ⟨z,LinearMap.range_eq_top.mp h⟩)
  have hl := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  rw [finrank_top,finrank_pi,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin,← Nat.mul_assoc] at hl
  refine ⟨hz.1,hz.2.1,hz.2.2,I,hI,?_⟩
  have h₂ := Nat.add_le_add_right hcharge (outsideRank38 u z I)
  rw [Nat.add_assoc (finrank ℂ (jacImage28 z))] at h₂
  rw [Nat.add_comm] at hrank
  exact h₂.trans_lt (Nat.add_lt_add_of_lt_of_le hl hrank)

#print axioms support_dimension38
#print axioms cheap_label38
#print axioms true_rank_charge38
end
end RectangularH3.FortyEight

namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r H M q : ℕ}

def radialClaim38 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (M d e : ℕ) : Prop :=
  ∃ i, finrank ℂ (wordPlane31 u z i) = M ∧
    d*finrank ℂ (LinearMap.range (localHessian38 u z i)) < e*M ∧
    (d-e)*M+2*d < d*finrank ℂ (LinearMap.ker (localHessian38 u z i))

theorem radical_gate38 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (ht : M ≤ L a b) (ha : 4≤a)
    (hp : ∀ i, finrank ℂ (wordPlane31 u z i) = M)
    (hq : ∀ i, finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map
      (wordSpace31 u z).mkQ) = L a b-M) (I : Finset (Fin r)) {d e : ℕ} (he : e≤d)
    (hc : d*outsideRank38 u z I < e*(I.card*M)) : radialClaim38 u z M d e := by
  obtain ⟨i,hi⟩ := cheap_label38 u z I hc
  refine ⟨i.val,hp _,hi,?_⟩
  have h₀ := congrArg (fun x : ℕ => d*x) (support_dimension38 u z i.val ht ha (hq i.val))
  have h₁ : (d-e)*M+e*M=d*M := by rw [← Nat.add_mul,Nat.sub_add_cancel he]
  linarith only [h₀,h₁,hi]

theorem charged_radical38 (hs : Strict a b c) (hc : 3*L a b≤c)
    (hq : 16≤q) (hlo : q*L a b ≤ deficit a b c)
    (he : deficit a b c < (q+1)*L a b) (hf : ¬SpanAt a b c)
    (hv : JointGenuine36 a b c H M) (h : WordWindow31 a b c H M) :
    ∃ u : KernelWord31 (expected a b c) a b c, WordSym31 u ∧ WordKer31 u ∧
      WordMax32 (expected a b c) a b c H ∧ Contact.Generic (fun z =>
        finrank ℂ (wordSpace31 u z) = expected a b c+H ∧
        radialClaim38 u z M 5 2 ∧
        (deficit a b c ≤ (q+1)*(L a b+1-(q+1)) → radialClaim38 u z M 8 3)) := by
  obtain ⟨u,hu,hk,hmax,hg⟩ := true_rank_charge38 hs hf hv
  refine ⟨u,hu,hk,hmax,?_⟩
  apply hg.mono
  rintro z ⟨hz,hp,hzq,I,hI,hcharge⟩
  have ha := hs.first
  have h₀ : a*b*c ≤ expected a b c*(a+b+c-2) := by
    rw [show a+b+c-2=L a b+c by unfold L;omega,Nat.mul_add]
    have h₁ := Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
    change expected a b c + deficit a b c = a*b at h₁
    rw [← h₁,Nat.add_mul]
    have h₂ := critical34 hs
    omega
  have hδ : outsideRank38 u z I + c*H < expected a b c*M + H*(L a b-M) := by omega
  have hm := h.2.2.2.2.1
  have hscale := ceil_scale38 hs he
  refine ⟨hz,radical_gate38 u z hm ha hp hzq I (by decide) ?_,?_⟩
  · rw [hI]
    exact fraction_budget38 hq hc (Nat.add_sub_of_le hm) hscale
      (cross_height38 hs hc hq hlo hv.basic h) hδ
  intro hneg
  apply radical_gate38 u z hm ha hp hzq I (by decide)
  rw [hI]
  exact negative_fraction38 hq hc (Nat.add_sub_of_le hm) hscale
    (negative_height38 hs hc hq hlo hneg hv.basic h) hδ

#print axioms radical_gate38
#print axioms charged_radical38
end
end RectangularH3.FortyEight
