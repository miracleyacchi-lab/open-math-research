import X2H0Card0134

namespace RectangularH3.X2

variable {K G I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*} [∀ u,Fintype (B u)]

/-- One receiver sees the two distinguished donors and all remaining
basic groups in the same raw chart. The two distinguished donors are
read from this same record, not from separately chosen parameters. -/
structure X2RawReceiver0134 (K G I J : Type*)
    (B Q T W WP WC : G → Type*) where
  donor : ∀ u, LiteralDonor0134 K (B u) (Q u ⊕ T u) I J
  w : ∀ u, W u → B u → K
  wp : ∀ u, WP u → B u → K
  wc : ∀ u, WC u → B u → K
  anchor : G → K

def X2RawReceiver0134.relabel (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (π : ∀ u, Equiv.Perm (B u)) : X2RawReceiver0134 K G I J B Q T W WP WC :=
  ⟨fun u => (A.donor u).relabel (π u), fun u l => coordRelabel (π u) (A.w u l),
   fun u l => coordRelabel (π u) (A.wp u l), fun u l => coordRelabel (π u) (A.wc u l),
   A.anchor⟩

abbrev coreMark0134 (i j : G) :=
  PrimaryMark0134 (B i) (T i) (W i) (WP i) ⊕
    SecondaryMark0134 (Q j) (T j) (W j) (WC j)

def X2RawReceiver0134.core (A : X2RawReceiver0134 K G I J B Q T W WP WC) (i j : G) :
    coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j → I × J → K :=
  literalCoreColumn0134 (A.donor i) (A.donor j)
    (A.w i) (A.wp i) (A.anchor j) (A.w j) (A.wc j)

abbrev selectedMark0134 (s : ∀ u,Finset (B u)) := Σ u, {l : B u // l∈s u}

def selectedRetime0134 (s : ∀ u,Finset (B u))
    (π : ∀ u,Equiv.Perm (B u)) : ∀ u,Finset (B u) :=
  fun u => (s u).map (π u).toEmbedding

def X2RawReceiver0134.selected (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (s : ∀ u,Finset (B u)) (l : selectedMark0134 s) : I × J → K :=
  ordinary0134 (A.donor l.1) (.inl l.2.val)

omit [∀ u,Fintype (B u)] in
theorem selected_images_orbit0134 (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (s : ∀ u,Finset (B u)) (π : ∀ u,Equiv.Perm (B u)) :
    Set.range ((A.relabel π).selected (selectedRetime0134 s π)) =
      Set.range (A.selected s) := by
  ext x
  constructor
  · rintro ⟨⟨u,l⟩,rfl⟩
    obtain ⟨v,hv,hvl⟩ := Finset.mem_map.mp l.property
    refine ⟨⟨u,⟨v,hv⟩⟩,?_⟩
    change ordinary0134 (A.donor u) (.inl v) =
      ordinary0134 ((A.donor u).relabel (π u)) (.inl l.val)
    rw [← hvl]
    exact (literal_ordinary_relabel0134 (A.donor u) (π u) (.inl v)).symm
  · rintro ⟨⟨u,l⟩,rfl⟩
    have h : π u l.val ∈ selectedRetime0134 s π u :=
      Finset.mem_map.mpr ⟨l.val,l.property,rfl⟩
    refine ⟨⟨u,⟨π u l.val,h⟩⟩,?_⟩
    exact literal_ordinary_relabel0134 (A.donor u) (π u) (.inl l.val)

theorem core_span_orbit0134 (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (π : ∀ u,Equiv.Perm (B u)) :
    Submodule.span K (Set.range ((A.relabel π).core i j)) =
      Submodule.span K (Set.range (A.core i j)) :=
  literal_core_span_relabel0134 (A.donor i) (A.donor j)
    (A.w i) (A.wp i) (A.anchor j) (A.w j) (A.wc j) (π i) (π j)

def X2RawReceiver0134.augmented (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (s : ∀ u,Finset (B u)) :
    Matrix (I×J) (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j ⊕
      selectedMark0134 s) K :=
  fun row col => Sum.elim (A.core i j) (A.selected s) col row

theorem augmented_span_exact0134 (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (s : ∀ u,Finset (B u)) :
    Submodule.span K (Set.range (A.augmented i j s).col) =
      Submodule.span K (Set.range (A.core i j)) ⊔ Submodule.span K (Set.range (A.selected s)) := by
  rw [← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨l,rfl⟩
    cases l with
    | inl l => exact Or.inl ⟨l,rfl⟩
    | inr l => exact Or.inr ⟨l,rfl⟩
  · rintro (⟨l,rfl⟩|⟨l,rfl⟩)
    · exact ⟨Sum.inl l,rfl⟩
    · exact ⟨Sum.inr l,rfl⟩

variable [Fintype G]
variable [∀ u,Fintype (Q u)] [∀ u,Fintype (T u)] [∀ u,Fintype (W u)]
variable [∀ u,Fintype (WP u)] [∀ u,Fintype (WC u)]

/-- Concrete rank transport for the full H0 plus the actual selected
ordinary labels, with the same raw record on both sides. -/
theorem augmented_rank_orbit0134 (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (s : ∀ u,Finset (B u)) (π : ∀ u,Equiv.Perm (B u)) :
    ((A.relabel π).augmented i j (selectedRetime0134 s π)).rank =
      (A.augmented i j s).rank := by
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols,
    augmented_span_exact0134,augmented_span_exact0134,
    core_span_orbit0134,selected_images_orbit0134]

#print axioms selected_images_orbit0134
#print axioms core_span_orbit0134
#print axioms augmented_span_exact0134
#print axioms augmented_rank_orbit0134

end RectangularH3.X2
