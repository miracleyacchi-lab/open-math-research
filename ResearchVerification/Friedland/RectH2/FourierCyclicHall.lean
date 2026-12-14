import ResearchVerification.Friedland.RectH2.FourierIntervalHall

/-! The omitted-slot cut and full-orbit case of cdf0c916 §3.
The interval bound is the local counting statement from the preceding
module; its realization by actual balanced Fourier exponent sets is separate. -/
namespace ResearchVerification.Friedland.RectH2.FourierCyclicHall

/-- Directed cyclic displacement at most m, including displacement zero. -/
def edge {L : ℕ} (m : ℕ) (x y : Fin L) : Prop :=
  (x.val ≤ y.val ∧ y.val - x.val ≤ m) ∨
  (y.val < x.val ∧ L - x.val + y.val ≤ m)

/-- Open the cyclic chart immediately after z; z is the last slot. -/
def cutCoord {L : ℕ} (z x : Fin L) : ℕ :=
  if z.val < x.val then x.val - (z.val + 1)
  else x.val + (L - 1 - z.val)

theorem cutCoord_lt {L : ℕ} (z x : Fin L) : cutCoord z x < L := by
  have hz := z.isLt
  have hx := x.isLt
  unfold cutCoord
  split <;> omega

theorem cutCoord_injective {L : ℕ} (z : Fin L) :
    Function.Injective (cutCoord z) := by
  intro x y h
  have hx' := x.isLt
  have hy' := y.isLt
  have hz' := z.isLt
  apply Fin.ext
  by_cases hx : z.val < x.val <;> by_cases hy : z.val < y.val <;>
    simp only [cutCoord, hx, hy, if_true, if_false] at h <;> omega

/-- If z is absent from the preceding slots of y, that interval does not
wrap in the chart starting immediately after z. -/
theorem gap_coord {L : ℕ} (m : ℕ) (z y : Fin L)
    (h : ¬ edge m z y) : m ≤ cutCoord z y := by
  have hz := z.isLt
  have hy := y.isLt
  unfold edge at h
  unfold cutCoord
  split <;> omega

/-- In that chart every admissible predecessor of y is an ordinary
interval predecessor, and conversely. -/
theorem edge_iff_linear {L : ℕ} (m : ℕ) (z x y : Fin L)
    (hy : m ≤ cutCoord z y) :
    edge m x y ↔ cutCoord z y - m ≤ cutCoord z x ∧
      cutCoord z x ≤ cutCoord z y := by
  have hx' := x.isLt
  have hy' := y.isLt
  have hz' := z.isLt
  by_cases hx : z.val < x.val <;> by_cases hy'': z.val < y.val <;>
    simp only [edge, cutCoord, hx, hy'', if_true, if_false] at hy ⊢ <;> omega

/-- Actual eligible inputs of a selected output subset. -/
noncomputable def neighbors {L : ℕ} (m : ℕ) (I S : Finset (Fin L)) :
    Finset (Fin L) := by
  classical
  exact I.filter (fun x => ∃ y ∈ S, edge m x y)

theorem mem_neighbors {L : ℕ} (m : ℕ) (I S : Finset (Fin L)) (x : Fin L) :
    x ∈ neighbors m I S ↔ x ∈ I ∧ ∃ y ∈ S, edge m x y := by
  classical
  simp [neighbors]

/-- The cut carries the actual cyclic neighbor set bijectively to the
linear union of intervals used by FourierIntervalHall. -/
theorem image_neighbors {L : ℕ} (m : ℕ) (I S : Finset (Fin L))
    (z : Fin L) (gap : ∀ y ∈ S, ¬ edge m z y) :
    (neighbors m I S).image (cutCoord z) =
      I.image (cutCoord z) ∩
        FourierIntervalHall.slots m (S.image (cutCoord z)) := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hxI, y, hyS, he⟩ := (mem_neighbors m I S x).mp hx
    have hl := (edge_iff_linear m z x y (gap_coord m z y (gap y hyS))).mp he
    apply Finset.mem_inter.mpr
    refine ⟨Finset.mem_image.mpr ⟨x, hxI, rfl⟩, ?_⟩
    unfold FourierIntervalHall.slots
    apply Finset.mem_biUnion.mpr
    exact ⟨cutCoord z y, Finset.mem_image.mpr ⟨y, hyS, rfl⟩, Finset.mem_Icc.mpr hl⟩
  · intro ha
    obtain ⟨haI, haS⟩ := Finset.mem_inter.mp ha
    obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp haI
    unfold FourierIntervalHall.slots at haS
    obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp haS
    obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hb
    have he := (edge_iff_linear m z x y (gap_coord m z y (gap y hyS))).mpr
      (Finset.mem_Icc.mp hxb)
    exact Finset.mem_image.mpr ⟨x, (mem_neighbors m I S x).mpr ⟨hxI, y, hyS, he⟩, rfl⟩

/-- This is precisely the full-orbit / omitted-slot dichotomy of §3.
The local bound is required in each translated chart, as supplied by the
balanced density calculation. The cut is selected separately for each S. -/
theorem cyclic_hall_count {L : ℕ} (m : ℕ) (I O : Finset (Fin L))
    (total : O.card ≤ I.card)
    (bound : ∀ (z : Fin L) (a b : ℕ),
      a ∈ O.image (cutCoord z) → b ∈ O.image (cutCoord z) →
      m ≤ a → a ≤ b →
      (O.image (cutCoord z) ∩ Finset.Icc a b).card ≤
        (I.image (cutCoord z) ∩ Finset.Icc (a - m) b).card)
    (S : Finset (Fin L)) (hSO : S ⊆ O) :
    S.card ≤ (neighbors m I S).card := by
  classical
  by_cases full : ∀ z : Fin L, ∃ y ∈ S, edge m z y
  · have he : neighbors m I S = I := by
      ext x
      rw [mem_neighbors]
      exact ⟨fun h => h.1, fun h => ⟨h, full x⟩⟩
    rw [he]
    exact (Finset.card_le_card hSO).trans total
  · obtain ⟨z, hz⟩ : ∃ z : Fin L, ∀ y ∈ S, ¬ edge m z y := by
      by_contra h
      apply full
      intro z
      by_contra hn
      apply h
      refine ⟨z, ?_⟩
      intro y hy he
      exact hn ⟨y, hy, he⟩
    have hSub : S.image (cutCoord z) ⊆ O.image (cutCoord z) := by
      intro a ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨y, hSO hy, rfl⟩
    have hmin : ∀ a ∈ S.image (cutCoord z), m ≤ a := by
      intro a ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
      exact gap_coord m z y (hz y hy)
    have hc := FourierIntervalHall.linear_hall_count m
      (I.image (cutCoord z)) (O.image (cutCoord z)) (bound z)
      (S.image (cutCoord z)) hSub hmin
    rw [← image_neighbors m I S z hz,
      Finset.card_image_of_injective _ (cutCoord_injective z),
      Finset.card_image_of_injective _ (cutCoord_injective z)] at hc
    exact hc

/-- Hall supplies a matching in the original cyclic coordinates. -/
theorem cyclic_matching {L : ℕ} (m : ℕ) (I O : Finset (Fin L))
    (total : O.card ≤ I.card)
    (bound : ∀ (z : Fin L) (a b : ℕ),
      a ∈ O.image (cutCoord z) → b ∈ O.image (cutCoord z) →
      m ≤ a → a ≤ b →
      (O.image (cutCoord z) ∩ Finset.Icc a b).card ≤
        (I.image (cutCoord z) ∩ Finset.Icc (a - m) b).card) :
    ∃ f : O → Fin L, Function.Injective f ∧
      ∀ y : O, f y ∈ I ∧ edge m (f y) y.val := by
  classical
  let t : O → Finset (Fin L) := fun y => I.filter (fun x => edge m x y.val)
  have hHall : ∀ S : Finset O, S.card ≤ (S.biUnion t).card := by
    intro S
    let T := S.image (fun y : O => y.val)
    have hTO : T ⊆ O := by
      intro y hy
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
      exact z.property
    have hc : T.card = S.card := Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext h)
    have he : S.biUnion t = neighbors m I T := by
      ext x
      rw [mem_neighbors]
      simp only [Finset.mem_biUnion, t, Finset.mem_filter]
      constructor
      · rintro ⟨y, hy, hx, hed⟩
        exact ⟨hx, y.val, Finset.mem_image.mpr ⟨y, hy, rfl⟩, hed⟩
      · rintro ⟨hx, y, hy, hed⟩
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨z, hz, hx, hed⟩
    rw [he, ← hc]
    exact cyclic_hall_count m I O total bound T hTO
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  refine ⟨f, hf, ?_⟩
  intro y
  simpa [t] using hmem y

/-- Attach the already proved mixed-density inequality to the cut argument.
The two cardinality bounds are the balanced-interval statements for the
actual orbit; they are kept explicit until the Fourier coordinates are
formalized. -/
theorem cyclic_matching_of_density {L : ℕ} (m A B u C : ℕ)
    (I O : Finset (Fin L)) (hA : 0 < A) (hB : 0 < B)
    (hd : C * A ≤ u * B) (hm : A - Nat.gcd A u ≤ m * u)
    (total : O.card ≤ I.card)
    (upper : ∀ (z : Fin L) (a b : ℕ), a ≤ b → b < L →
      (O.image (cutCoord z) ∩ Finset.Icc a b).card ≤
        FourierDensity.ceilCount ((b - a + 1) * C) B)
    (lower : ∀ (z : Fin L) (a b : ℕ), a ≤ b → b < L →
      (b - a + 1) * u / A ≤
        (I.image (cutCoord z) ∩ Finset.Icc a b).card) :
    ∃ f : O → Fin L, Function.Injective f ∧
      ∀ y : O, f y ∈ I ∧ edge m (f y) y.val := by
  apply cyclic_matching m I O total
  intro z a b _ hb hma hab
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
  have hb' := cutCoord_lt z y
  have hlen : cutCoord z y - (a - m) + 1 =
      (cutCoord z y - a + 1) + m := by omega
  have hl := lower z (a - m) (cutCoord z y) (by omega) hb'
  rw [hlen] at hl
  exact (upper z a (cutCoord z y) hab hb').trans
    ((FourierIntervalHall.mixed_density_bound A B u C m
      (cutCoord z y - a + 1) hA hB hd hm).trans hl)

#print axioms gap_coord
#print axioms edge_iff_linear
#print axioms cyclic_hall_count
#print axioms cyclic_matching
#print axioms cyclic_matching_of_density
end ResearchVerification.Friedland.RectH2.FourierCyclicHall
