import MarkAvoid35
import StarClip34

/-! Exact determinantal exclusion at all marked pairs, uniformly in
a form chosen afterwards. The free scalar is removed in each chart. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b r : ℕ}

abbrev Param38 (I : Finset (Fin a)) (j : ↥I × Fin b) :=
  {k : ↥I × Fin b // k ≠ j} ⊕ (↥(Iᶜ) × ↥I)

def pivot38 {I : Finset (Fin a)} (j : ↥I × Fin b) (k : ↥I × Fin b) :
    MvPolynomial (Param38 I j) ℂ := if h : k ≠ j then X (.inl ⟨k,h⟩) else 1

def chart38 (I : Finset (Fin a)) (j : ↥I × Fin b) (i : Fin a) (k : Fin b) :
    MvPolynomial (Param38 I j) ℂ :=
  if hi : i ∈ I then pivot38 j (⟨i,hi⟩,k)
  else ∑ s : ↥I, X (.inr (⟨i,Finset.mem_compl.mpr hi⟩,s)) * pivot38 j (s,k)

theorem chart_card38 (I : Finset (Fin a)) (j : ↥I × Fin b) :
    Fintype.card (Param38 I j)+1 = I.card*b+(a-I.card)*I.card := by
  have h := Fintype.card_subtype_compl (fun x : ↥I × Fin b => x=j)
  rw [Fintype.card_subtype_eq] at h
  have hp := Fintype.card_pos_iff.mpr (show Nonempty (↥I × Fin b) from ⟨j⟩)
  have ht : Fintype.card {k : ↥I × Fin b // k ≠ j}+1 = Fintype.card (↥I × Fin b) := by
    rw [show Fintype.card {k : ↥I × Fin b // k ≠ j} = Fintype.card (↥I × Fin b)-1 from h]
    omega
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at ht
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,
    Finset.card_compl,Fintype.card_fin]
  omega

def rdim38 (F : Fin a → Fin b → ℂ) := finrank ℂ (Submodule.span ℂ (Set.range F))

theorem chart_value38 (F : Fin a → Fin b → ℂ) (h : F ≠ 0) :
    ∃ (I : Finset (Fin a)) (j : ↥I × Fin b) (s : Param38 I j → ℂ) (u : ℂ),
      I.card = rdim38 F ∧ u≠0 ∧ value33 (chart38 I j) s = u • F := by
  classical
  obtain ⟨κ,t,ht,hb,hi⟩ := exists_linearIndependent' ℂ F
  let _ : Fintype κ := Fintype.ofInjective t ht
  let I := Finset.univ.image t
  have hc : I.card = rdim38 F := by
    unfold I rdim38
    rw [Finset.card_image_of_injective _ ht,Finset.card_univ,← hb,finrank_span_eq_card hi]
  have hmem (v : Fin a) : F v ∈ Submodule.span ℂ (Set.range (fun j : ↥I => F j.val)) := by
    have hm : F v ∈ Submodule.span ℂ (Set.range (F ∘ t)) := by
      rw [hb];exact Submodule.subset_span (Set.mem_range_self v)
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨k,rfl⟩
    exact ⟨⟨t k,Finset.mem_image_of_mem t (Finset.mem_univ k)⟩,rfl⟩
  choose c he using fun v => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hmem v)
  have hex : ∃ j : ↥I × Fin b, F j.1.val j.2 ≠ 0 := by
    by_contra! hn
    have hF (i : ↥I) : F i.val = 0 := funext fun k => hn (i,k)
    apply h
    funext v
    exact (he v).symm.trans (by simp [hF])
  obtain ⟨j,hj⟩ := hex
  let u := (F j.1.val j.2)⁻¹
  let s : Param38 I j → ℂ := Sum.elim
    (fun k => u*F k.val.1.val k.val.2) (fun p => c p.1.val p.2)
  have hv (k : ↥I × Fin b) : eval s (pivot38 j k) = u*F k.1.val k.2 := by
    unfold pivot38
    split
    · rw [eval_X];rfl
    · rename_i hk
      rw [not_ne_iff.mp hk,map_one]
      exact (inv_mul_cancel₀ hj).symm
  refine ⟨I,j,s,u,hc,inv_ne_zero hj,?_⟩
  funext i k
  change eval s (chart38 I j i k) = u * F i k
  unfold chart38
  split
  · rename_i hi';exact hv (⟨i,hi'⟩,k)
  · rw [map_sum,← he i,Finset.sum_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul,eval_X,hv]
    exact mul_left_comm (c i l) u (F l.val k)

def PolarMark38 (z : Fin r × Block33 a b → ℂ) : Prop :=
  ∀ F : Fin a → Fin b → ℂ, F ≠ 0 → (∀ i : Fin r, pairValue33 F (fun t => z (i,t)) = 0) →
    r < rdim38 F*b+(a-rdim38 F)*rdim38 F

theorem polar_marks38 : Contact.Generic (PolarMark38 (a:=a) (b:=b) (r:=r)) := by
  classical
  have h (I : Finset (Fin a)) (j : ↥I × Fin b) :
      Contact.Generic (fun z : Fin r × Block33 a b → ℂ =>
        I.card*b+(a-I.card)*I.card ≤ r → ∀ s, (∀ i : Fin r,
        pairValue33 (value33 (chart38 I j) s) (fun t => z (i,t)) = 0) →
          value33 (chart38 I j) s = 0) := by
    by_cases hc : I.card*b+(a-I.card)*I.card ≤ r
    · have hs : Fintype.card (Param38 I j) < r := (chart_card38 I j).trans_le hc
      exact (short_family33 (chart38 I j) hs).mono fun _ hx _ => hx
    exact ⟨1,one_ne_zero,fun _ _ hx => False.elim (hc hx)⟩
  apply (Contact.generic_forall fun I => Contact.generic_forall (h I)).mono
  intro z hz F hF hmarks
  obtain ⟨I,j,s,u,hc,hu,he⟩ := chart_value38 F hF
  by_contra! hn
  rw [← hc] at hn
  have hZ := hz I j hn s
  rw [he] at hZ
  apply smul_ne_zero hu hF
  apply hZ
  intro i
  have hh := congrArg (fun x : ℂ => u*x) (hmarks i)
  simp only [pairValue33,dot33,Pi.smul_apply,smul_eq_mul,mul_zero,Finset.mul_sum,
    Finset.sum_mul,mul_assoc] at hh ⊢
  exact hh

#print axioms chart_card38
#print axioms chart_value38
#print axioms polar_marks38
end
end RectangularH3.FortyEight
