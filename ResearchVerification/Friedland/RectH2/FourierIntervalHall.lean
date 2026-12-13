import ResearchVerification.Friedland.RectH2.FourierDensity
import Mathlib.Combinatorics.Hall.Basic

/-! The interval-component counting argument in cdf0c916 §3, in a
linear coordinate after cutting a cyclic orbit at an omitted slot. -/
namespace ResearchVerification.Friedland.RectH2.FourierIntervalHall

/-- The union of the preceding closed intervals of the selected outputs. -/
def slots (m : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun y => Finset.Icc (y - m) y)

private theorem mem_slots {m x : ℕ} {S : Finset ℕ} :
    x ∈ slots m S ↔ ∃ y ∈ S, y - m ≤ x ∧ x ≤ y := by
  simp [slots, Finset.mem_Icc]

private theorem slots_mono (m : ℕ) {S T : Finset ℕ} (h : S ⊆ T) :
    slots m S ⊆ slots m T := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_slots.mp hx
  exact mem_slots.mpr ⟨y, h hy, hxy⟩

private theorem le_ceil_mul (x A : ℕ) (hA : 0 < A) :
    x ≤ FourierDensity.ceilCount x A * A := by
  have hs := Nat.div_add_mod x A
  have hr := Nat.mod_lt x hA
  by_cases hz : x % A = 0
  · simp only [FourierDensity.ceilCount, hz, if_true, add_zero]
    rw [mul_comm (x / A) A]
    omega
  · simp only [FourierDensity.ceilCount, hz, if_false]
    rw [show (x / A + 1) * A = A * (x / A) + A by ring]
    omega

private theorem ceil_le_of_le_mul (x A k : ℕ) (hA : 0 < A)
    (h : x ≤ k * A) : FourierDensity.ceilCount x A ≤ k := by
  have hs := Nat.div_add_mod x A
  by_cases hz : x % A = 0
  · simp only [FourierDensity.ceilCount, hz, if_true, add_zero]
    by_contra hn
    have hlt : k < x / A := by omega
    have hp := Nat.mul_lt_mul_of_pos_right hlt hA
    rw [mul_comm (x / A) A] at hp
    omega
  · simp only [FourierDensity.ceilCount, hz, if_false]
    by_contra hn
    have hle : k ≤ x / A := by omega
    have hp := Nat.mul_le_mul_right A hle
    rw [mul_comm (x / A) A] at hp
    omega

/-- The mixed-density comparison in cdf0c916 §3, with rho = u/A and
sigma = C/B. This explicitly connects the verified gcd threshold to
interval counts of the smaller-density set. -/
theorem mixed_density_bound (A B u C m ell : ℕ) (hA : 0 < A) (hB : 0 < B)
    (hd : C * A ≤ u * B) (hm : A - Nat.gcd A u ≤ m * u) :
    FourierDensity.ceilCount (ell * C) B ≤ (ell + m) * u / A := by
  let k := FourierDensity.ceilCount (ell * u) A
  have hk : ell * u ≤ k * A := le_ceil_mul _ _ hA
  have hc : ell * C * A ≤ k * B * A := by
    calc
      _ = ell * (C * A) := by ring
      _ ≤ ell * (u * B) := Nat.mul_le_mul_left ell hd
      _ = (ell * u) * B := by ring
      _ ≤ (k * A) * B := Nat.mul_le_mul_right B hk
      _ = k * B * A := by ring
  have hc' : ell * C ≤ k * B := by
    by_contra hn
    have hlt : k * B < ell * C := by omega
    exact (not_lt_of_ge hc) (Nat.mul_lt_mul_of_pos_right hlt hA)
  exact (ceil_le_of_le_mul _ _ _ hB hc').trans
    (FourierDensity.floor_add_ge_ceil A u m ell hA hm)

/-- A finite interval union can be split at a missing slot. The interval
cardinality inequality then implies the full Hall inequality for every
selected subset in the linear chart. The hypothesis is precisely the
local interval comparison in the original proof, not a geometric gate. -/
theorem linear_hall_count (m : ℕ) (I O : Finset ℕ)
    (bound : ∀ a b : ℕ, a ∈ O → b ∈ O → m ≤ a → a ≤ b →
      (O ∩ Finset.Icc a b).card ≤ (I ∩ Finset.Icc (a - m) b).card)
    (S : Finset ℕ) (hSO : S ⊆ O) (hmS : ∀ y ∈ S, m ≤ y) :
    S.card ≤ (I ∩ slots m S).card := by
  classical
  revert hSO hmS
  refine Finset.strongInductionOn S ?_
  intro S ih hSO hmS
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    let b := S.max' hS
    have ha : a ∈ S := Finset.min'_mem S hS
    have hb : b ∈ S := Finset.max'_mem S hS
    have hab : a ≤ b := Finset.min'_le S b hb
    have hma : m ≤ a := hmS a ha
    have hlo : ∀ y ∈ S, a ≤ y := fun y hy => Finset.min'_le S y hy
    have hhi : ∀ y ∈ S, y ≤ b := fun y hy => Finset.le_max' S y hy
    by_cases hfull : Finset.Icc (a - m) b ⊆ slots m S
    · have h₁ : S ⊆ O ∩ Finset.Icc a b := by
        intro y hy
        exact Finset.mem_inter.mpr ⟨hSO hy, Finset.mem_Icc.mpr ⟨hlo y hy, hhi y hy⟩⟩
      have h₂ : I ∩ Finset.Icc (a - m) b ⊆ I ∩ slots m S := by
        intro x hx
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
          hfull (Finset.mem_inter.mp hx).2⟩
      exact (Finset.card_le_card h₁).trans ((bound a b (hSO ha) (hSO hb) hma hab).trans (Finset.card_le_card h₂))
    · have hex : ∃ z ∈ Finset.Icc (a - m) b, z ∉ slots m S := by
        by_contra hn
        apply hfull
        intro z hz
        by_contra hh
        exact hn ⟨z, hz, hh⟩
      obtain ⟨z, hz, hgap⟩ := hex
      have hz' := Finset.mem_Icc.mp hz
      have haz : a < z := by
        by_contra h
        exact hgap (mem_slots.mpr ⟨a, ha, hz'.1, by omega⟩)
      have hzb : z < b := by
        by_contra h
        have he : z = b := by omega
        exact hgap (mem_slots.mpr ⟨b, hb, by omega, hz'.2⟩)
      let SL := S.filter (fun y => y < z)
      let SR := S.filter (fun y => z < y)
      have hL : SL ⊆ S := fun _ hy => (Finset.mem_filter.mp hy).1
      have hR : SR ⊆ S := fun _ hy => (Finset.mem_filter.mp hy).1
      have hLs : SL ⊂ S := by
        apply lt_of_le_of_ne hL
        intro he
        have h : b ∈ SL := he.symm ▸ hb
        exact (not_lt_of_ge hzb.le) (Finset.mem_filter.mp h).2
      have hRs : SR ⊂ S := by
        apply lt_of_le_of_ne hR
        intro he
        have h : a ∈ SR := he.symm ▸ ha
        exact (not_lt_of_ge haz.le) (Finset.mem_filter.mp h).2
      have hUnion : SL ∪ SR = S := by
        ext y
        simp only [SL, SR, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
        · intro hy
          have hne : y ≠ z := by
            intro he
            subst y
            exact hgap (mem_slots.mpr ⟨z, hy, Nat.sub_le _ _, le_rfl⟩)
          rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inl ⟨hy, h⟩
          · exact Or.inr ⟨hy, h⟩
      have hDisj : Disjoint SL SR := Finset.disjoint_left.mpr (by
        intro y hl hr
        have h₁ := (Finset.mem_filter.mp hl).2
        have h₂ := (Finset.mem_filter.mp hr).2
        omega)
      have hCL := ih SL hLs (hL.trans hSO) (fun y hy => hmS y (hL hy))
      have hCR := ih SR hRs (hR.trans hSO) (fun y hy => hmS y (hR hy))
      have hND : Disjoint (I ∩ slots m SL) (I ∩ slots m SR) := by
        apply Finset.disjoint_left.mpr
        intro x hl hr
        obtain ⟨yl, hyl, _, hxl⟩ := mem_slots.mp (Finset.mem_inter.mp hl).2
        obtain ⟨yr, hyr, hxr, _⟩ := mem_slots.mp (Finset.mem_inter.mp hr).2
        have hyl' := (Finset.mem_filter.mp hyl).2
        have hyr' := (Finset.mem_filter.mp hyr).2
        exact hgap (mem_slots.mpr ⟨yr, hR hyr, by omega, hyr'.le⟩)
      have hNU : (I ∩ slots m SL) ∪ (I ∩ slots m SR) ⊆ I ∩ slots m S := by
        intro x hx
        rcases Finset.mem_union.mp hx with hl | hr
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hl).1,
            slots_mono m hL (Finset.mem_inter.mp hl).2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1,
            slots_mono m hR (Finset.mem_inter.mp hr).2⟩
      have hCards := Finset.card_le_card hNU
      rw [Finset.card_union_of_disjoint hND] at hCards
      have hsum : SL.card + SR.card = S.card := by
        rw [← Finset.card_union_of_disjoint hDisj, hUnion]
      omega
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [he]

/-- Apply Mathlib Hall to the interval count, with the output subtype as
index type. This is the linear-chart matching, not yet the cyclic theorem. -/
theorem linear_matching (m : ℕ) (I O : Finset ℕ)
    (bound : ∀ a b : ℕ, a ∈ O → b ∈ O → m ≤ a → a ≤ b →
      (O ∩ Finset.Icc a b).card ≤ (I ∩ Finset.Icc (a - m) b).card)
    (hmO : ∀ y ∈ O, m ≤ y) :
    ∃ f : O → ℕ, Function.Injective f ∧
      ∀ y : O, f y ∈ I ∧ y.val - m ≤ f y ∧ f y ≤ y.val := by
  classical
  let t : O → Finset ℕ := fun y => I ∩ Finset.Icc (y.val - m) y.val
  have hHall : ∀ S : Finset O, S.card ≤ (S.biUnion t).card := by
    intro S
    let T := S.image (fun y : O => y.val)
    have hTO : T ⊆ O := by
      intro y hy
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
      exact z.property
    have hc : T.card = S.card := Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext h)
    have h := linear_hall_count m I O bound T hTO (fun y hy => hmO y (hTO hy))
    have he : S.biUnion t = I ∩ slots m T := by
      ext x
      simp only [Finset.mem_biUnion, t, Finset.mem_inter, Finset.mem_Icc, mem_slots]
      constructor
      · rintro ⟨y, hy, hxI, h₁, h₂⟩
        exact ⟨hxI, y.val, Finset.mem_image.mpr ⟨y, hy, rfl⟩, h₁, h₂⟩
      · rintro ⟨hxI, y, hy, h₁, h₂⟩
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨z, hz, hxI, h₁, h₂⟩
    rw [he, ← hc]
    exact h
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  refine ⟨f, hf, ?_⟩
  intro y
  simpa [t, Finset.mem_Icc] using hmem y

#print axioms mixed_density_bound
#print axioms linear_hall_count
#print axioms linear_matching
end ResearchVerification.Friedland.RectH2.FourierIntervalHall
