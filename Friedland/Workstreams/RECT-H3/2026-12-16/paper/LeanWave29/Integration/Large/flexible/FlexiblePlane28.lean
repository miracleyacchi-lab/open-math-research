import PaddedSelection28

/-! The numerical test may retain any positive extra rank within
    capacity, without a divisibility loss in the tangent saving. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c p d H ρ w n q₀ a₀ : ℕ} {scale Kmax : ℝ}

theorem no_partial_plane28 (hs : Strict a b c) (hρ : 0 < ρ)
    (hp : p ≤ a) (hb : p+d ≤ b) (hsize : H+ρ ≤ p*d)
    (hw : a+b ≤ w+d+2) (hq : q₀ ≤ deficit a b c / b) (ha : a₀ ≤ a)
    (hscale : 0 < scale) (hk : 0 ≤ Kmax) (hB : 0 < B (n+1) q₀ a₀)
    (hkq : ∀ j : Fin b, (quota b (deficit a b c) j : ℝ) ≤ Kmax)
    (htest : PointTest n b q₀ a₀ H (expected a b c-p) ρ scale Kmax ((H+ρ)*w : ℕ))
    (hd : Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      finrank ℂ (trueSpace28 z) = expected a b c + H))
    (i : Fin (expected a b c)) :
    ¬ Contact.Generic (OwnerMotion28 (a := a) (b := b) (c := c) d i) := by
  intro hg
  have hr := hp.trans (hs.ordered₁.trans (hs.ordered₂.trans (strict_labels28 hs)).le)
  obtain ⟨t,out,ho⟩ := owner_partition28 hr
  let P := p*d-H
  have hP : H+P = p*d := by unfold P; omega
  let e : Fin (H+P) ≃ Fin p × Fin d :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin,Fintype.card_prod,hP])
  have ht (l) : t (e l).1 ∉ Set.range out := by
    change t (e l).1 ∈ (Set.range out)ᶜ
    rw [ho]
    exact Set.mem_range_self _
  have htrue : Contact.Generic (trueContacts28 a b c H P out (fun l => t (e l).1)) := by
    apply (hd.and (joint_owners28 hs hp hb t out ho i hg)).mono
    rintro z ⟨hz,u,hu,hi⟩
    exact true_witness28 out _ z hz (fun l => u (e l).1 (e l).2)
      (fun l => hu _ _) (hi.comp e e.injective)
  obtain ⟨F,hsym,haug⟩ := true_augmented28 out _ htrue
  obtain ⟨F',hsym',hpt⟩ := reduce_auxiliary28 (expected_pos_lt_product hs).2.le
    out _ F (thirdAction28 out c) rfl (fun _ _ => rfl) hsym haug
  refine no_padded28 hs hρ out _ ht (show ρ ≤ P by omega) F' hsym' ?_
    hq ha hscale hk hB hkq htest hpt
  intro l
  have h := fiber_size28 t e l
  omega

def PlaneTest28 (a b c H d : ℕ) : Prop :=
  ∃ (p ρ w n q₀ a₀ : ℕ) (scale Kmax : ℝ),
    0 < ρ ∧ p ≤ a ∧ p+d ≤ b ∧ H+ρ ≤ p*d ∧
    a+b ≤ w+d+2 ∧ q₀ ≤ deficit a b c / b ∧ a₀ ≤ a ∧
    0 < scale ∧ 0 ≤ Kmax ∧ 0 < B (n+1) q₀ a₀ ∧
    (∀ j : Fin b, (quota b (deficit a b c) j : ℝ) ≤ Kmax) ∧
    PointTest n b q₀ a₀ H (expected a b c-p) ρ scale Kmax ((H+ρ)*w : ℕ)

theorem no_plane_test28 (hs : Strict a b c)
    (hd : Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      finrank ℂ (trueSpace28 z) = expected a b c + H))
    (i : Fin (expected a b c))
    (hg : Contact.Generic (OwnerMotion28 (a := a) (b := b) (c := c) d i)) :
    ¬ PlaneTest28 a b c H d := by
  rintro ⟨p,ρ,w,n,q₀,a₀,scale,Kmax,hρ,hp,hb,hsize,hw,hq,ha,hscale,hk,hB,hkq,htest⟩
  exact no_partial_plane28 hs hρ hp hb hsize hw hq ha hscale hk hB hkq htest hd i hg

theorem genuine_obstruction28 (hs : Strict a b c) (hf : ¬ SpanAt a b c) :
    ∃ H, 0 < H ∧ H < deficit a b c ∧
      Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
        finrank ℂ (trueSpace28 z) = expected a b c + H ∧
        ∀ i, ∃ u ∈ jacKernel28 z, component28 z i u ∉ radialSpan28 z) ∧
      ¬ PlaneTest28 a b c H 1 ∧
      ∀ d i, Contact.Generic (OwnerMotion28 (a := a) (b := b) (c := c)
        (r := expected a b c) d i) → ¬ PlaneTest28 a b c H d := by
  obtain ⟨H,hH,he,hg⟩ := true_interval28 hs hf
  have hd := hg.mono (fun _ h => h.1)
  let i : Fin (expected a b c) := ⟨0,(expected_pos_lt_product hs).1⟩
  exact ⟨H,hH,he,hg,no_plane_test28 hs hd i (one_owner28 hs hf i),
    fun _ j hj => no_plane_test28 hs hd j hj⟩

#print axioms no_partial_plane28
#print axioms no_plane_test28
#print axioms genuine_obstruction28
end
end RectangularH3.FortyEight
