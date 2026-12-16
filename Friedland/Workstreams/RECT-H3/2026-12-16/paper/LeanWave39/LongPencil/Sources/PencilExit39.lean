import PencilIncidence39
import SharpMixed33
import SharpSlope39

/-! True maximal-word contact bound via one-sided pencil submersion.
Upper incidence cost comes from movements of the selected actual
tangents. Lower cost is full rank for every dependent choice of S,C. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c H M ρ N p d K w : ℕ}

def PencilGate39 (a b c N ρ K : ℕ) : Prop :=
  0 < ρ ∧ (∀ t≤a, expected a b c < t*b+(a-t)*t → K≤t) ∧ ρ*(a*b)<(N-ρ+1)*(K-ρ)

theorem pencil_count39 (out : Fin N ↪ Fin (expected a b c))
    (h : PencilGate39 a b c N ρ K)
    (hg : Contact.Generic (IntrinsicProfile28 (a:=a) (b:=b) H ρ w out)) :
    ρ*(deficit a b c-H) ≤ (H+ρ)*w := by
  obtain ⟨z,⟨hz,hp⟩,hs⟩ :=
    ((hg.and polar_marks38).and (pencil_avoid39 h.2.2)).nonempty
  obtain ⟨he,he',S,A,hS,hr,hA,hc⟩ := intrinsic_incidence28 out z hz
  have hi := full_pencil39 S z hp hs h.2.1 hr out A hA he he'
  have hQ : finrank ℂ ((Fin b → Fin a → ℂ) ⧸ S) = deficit a b c-H := by
    have h₀ := Submodule.finrank_quotient_add_finrank S
    have h₁ : finrank ℂ (Fin b → Fin a → ℂ) = a*b := by
      rw [finrank_pi_fintype];simp [Nat.mul_comm b a]
    unfold deficit
    omega
  rw [hi,finrank_top,finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,hQ] at hc
  exact Nat.cast_le.mp hc

theorem pencil_contacts39 (S : SymmetricPlanes31 (expected a b c) a b c) (hs : Strict a b c)
    (out : Fin N ↪ Fin (expected a b c)) (t : Fin (H+ρ) → Fin (expected a b c))
    (ht : ∀ l, t l ∉ Set.range out)
    (hcost : Contact.Generic (fun z => CostCap30 (z ∘ Sum.inl) (S.space z) (L a b-M)))
    (hg : Contact.Generic (familyContacts31 S H ρ out t))
    (h : PencilGate39 a b c N ρ K) :
    ρ*(deficit a b c-H) ≤ (H+ρ)*(L a b-M) := by
  have hr := (expected_pos_lt_product hs).2.le
  obtain ⟨F,hstable,hpt⟩ := family_transfer31 S hr out t hg hcost
  obtain ⟨u,v,hst,ho⟩ := arbitrary_lifts28 hr out t ht F hstable (hpt.mono fun _ h => h.1)
  have hR (i) : sectionEq28 F (radialSection28 a b i) := by
    apply section_generic28 _ _
    apply ho.mono
    intro z hz
    rw [radial_value28]
    exact hz.2.1 i
  have hX (i) : sectionEq28 F (liftSection28 (t i) (u i) (v i)) :=
    section_generic28 _ _ (ho.mono (fun _ h => h.2.2.1 i))
  apply pencil_count39 out h
  apply intrinsic_sections28 hr h.1 out t ht u v F hR hX
  apply ((ho.and hpt).and (lift_symmetry28 (ρ := ρ) out _ hst)).mono
  rintro z ⟨⟨⟨hd,_,_,hi⟩,⟨_,hc⟩⟩,hu⟩
  exact ⟨hd,hi,fun l => hc (t l),hu⟩

theorem pencil_genuine39 (hs : Strict a b c) (hv : GenuineMax33 a b c H M)
    (hp : p≤a) (hb : p+d≤b) (hd : d≤M) (hsize : H+ρ≤p*d)
    (h : PencilGate39 a b c (expected a b c-p) ρ K) :
    ρ*(deficit a b c-H) ≤ (H+ρ)*(L a b-M) := by
  obtain ⟨w,hw,_,_,hg⟩ := hv
  let S := word_family31 w hw
  have hr := hp.trans (hs.ordered₁.trans (hs.ordered₂.trans (strict_labels28 hs)).le)
  obtain ⟨t,out,ho⟩ := owner_partition28 hr
  obtain ⟨e⟩ : Nonempty (Fin (H+ρ) ↪ Fin p × Fin d) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_fin,Fintype.card_prod] using hsize)
  have ht (l) : t (e l).1 ∉ Set.range out := by
    change t (e l).1 ∈ (Set.range out)ᶜ
    rw [ho]
    exact Set.mem_range_self _
  refine pencil_contacts39 S hs out (fun l => t (e l).1) ht
    (hg.mono fun _ hz i => (hz.2.2 i).le) ?_ h
  apply (hg.and (sym_joint31 S hs hp hb t out ho
    (hg.mono fun _ h i => hd.trans (h.2.1 i).ge))).mono
  rintro z ⟨hz,u,hu,hi⟩
  refine ⟨hz.1,fun l => component28 z (t (e l).1) (u (e l).1 (e l).2),?_,hi.comp e e.injective⟩
  exact fun l => ⟨in_tangent30 _ _ _,hu _ _⟩

#print axioms pencil_count39
#print axioms pencil_contacts39
#print axioms pencil_genuine39
end
end RectangularH3.FortyEight

/-! No genericity assumptions on an obstruction are introduced.
The chart avoidance is taken jointly with the *actual* moving
contact restricted to its intrinsic owner pattern. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c H M : ℕ}

theorem pencil_scale39 (hs : Strict a b c) (hc : 3*L a b ≤ c) :
    3*(a*b) ≤ 4*expected a b c := by
  have hE : 4*deficit a b c ≤ a*b := deficit_scale32 hs (by omega)
  have hR : expected a b c + deficit a b c = a*b :=
    Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  omega

theorem pencil_ten39 (hs : Strict a b c) (hc : 3*L a b ≤ c) (hf : ¬SpanAt a b c)
    (hv : JointGenuine36 a b c H M) (h : SharpWindow33 a b c H M)
    (hE : 19*L a b ≤ 7*deficit a b c) : a < 10*M := by
  by_contra! hn
  have hM := h.1.2.2.1
  have hb := hs.ordered₁
  have h₀ : 12 ≤ b := by
    by_contra! hb'
    have h₁ : 4*deficit a b c ≤ a*b := deficit_scale32 hs (by omega)
    have h₂ := Nat.mul_le_mul_left a (show b≤11 by omega)
    unfold L at hE
    omega
  have hr := pencil_scale39 hs hc
  obtain ⟨hh,hsize⟩ := charged_slope39 hs hc hf hv h (by omega)
  let p := a - 2*M
  have hp : p≤a ∧ p+M≤b := by unfold p;omega
  have hslot : H+2*M≤p*M := by
    have h₁ := Nat.mul_le_mul_right M (show a+10≤4*p by unfold p;omega)
    linarith only [hsize,h₁]
  have hg : PencilGate39 a b c (expected a b c-p) (2*M) (5*M) := by
    refine ⟨by omega,fun t ht he => ?_,?_⟩
    · have := gate_min39 hb hr he ht
      omega
    · have h₁ := Nat.mul_lt_mul_of_pos_right (gate_count39 h₀ hr) hM
      rw [show expected a b c-p-2*M+1=expected a b c-a+1 by unfold p;omega,
          show 5*M-2*M=3*M by omega]
      linarith only [h₁]
  exact gate_two39 hE (by unfold L;omega) hh
    (pencil_genuine39 hs hv.basic hp.1 hp.2 le_rfl hslot hg)

theorem pencil_sixteen39 (hs : Strict a b c) (hc : 3*L a b ≤ c) (hf : ¬SpanAt a b c)
    (hv : JointGenuine36 a b c H M) (h : SharpWindow33 a b c H M)
    (hE : 85*L a b ≤ 46*deficit a b c) : a < 16*M := by
  by_contra! hn
  have hM := h.1.2.2.1
  have hb := hs.ordered₁
  have hr := pencil_scale39 hs hc
  obtain ⟨hh,hsize⟩ := charged_slope39 hs hc hf hv h (by omega)
  let p := a - 3*M
  have hp : p≤a ∧ p+M≤b := by unfold p;omega
  have hslot : H+3*M≤p*M := by
    have h₁ := Nat.mul_le_mul_right M (show a+14≤4*p by unfold p;omega)
    linarith only [hsize,h₁]
  have hg : PencilGate39 a b c (expected a b c-p) (3*M) (8*M) := by
    refine ⟨by omega,fun t ht he => ?_,?_⟩
    · have := gate_min39 hb hr he ht
      omega
    · have h₁ : 2*(a*b)<3*(expected a b c-a+1) := gate_count39 (by omega) hr
      have h₂ := Nat.mul_lt_mul_of_pos_right
        (show 3*(a*b)<5*(expected a b c-a+1) by omega) hM
      rw [show expected a b c-p-3*M+1=expected a b c-a+1 by unfold p;omega,
          show 8*M-3*M=5*M by omega]
      linarith only [h₂]
  exact gate_three39 hE (by unfold L;omega) hh
    (pencil_genuine39 hs hv.basic hp.1 hp.2 le_rfl hslot hg)

#print axioms pencil_scale39
#print axioms pencil_ten39
#print axioms pencil_sixteen39
end
end RectangularH3.FortyEight
