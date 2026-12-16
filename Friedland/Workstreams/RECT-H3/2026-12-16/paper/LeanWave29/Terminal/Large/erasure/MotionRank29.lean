import ErasedSpan29

/-! Detect projected kernel rank at a single maximal point; extend its
    chosen motions on a common open with independence modulo all radials.
    This permits a numerical lower bound to witness actual owner motion. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r d : ℕ}

def FullMotion29 (d : ℕ) (i : Fin r) (z : TripleMarks28 r a b c → ℂ) : Prop :=
  ∃ u : Fin d → Vel28 r a b c → ℂ, (∀ l, u l ∈ jacKernel28 z) ∧
    LinearIndependent ℂ (fun l => (radialSpan28 z).mkQ (component28 z i (u l)))

theorem full_iff_rank29 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :
    FullMotion29 d i z ↔ d ≤ finrank ℂ (motion29 z i) := by
  constructor
  · rintro ⟨u,hu,hi⟩
    have h : Submodule.span ℂ (Set.range
        (fun l => (radialSpan28 z).mkQ (component28 z i (u l)))) ≤ motion29 z i := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      exact ⟨_,⟨u l,hu l,rfl⟩,rfl⟩
    simpa only [finrank_span_eq_card hi,Fintype.card_fin] using Submodule.finrank_mono h
  · intro h
    let J := motion29 z i
    let B := Module.finBasis ℂ J
    let e := Fin.castLEEmb h
    have hk (l : Fin d) : ∃ u ∈ jacKernel28 z,
        (radialSpan28 z).mkQ (component28 z i u) = (B (e l)).val := by
      obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := (B (e l)).property
      exact ⟨u,hu,he⟩
    choose u hu he using hk
    refine ⟨u,hu,?_⟩
    simp_rw [he]
    exact (B.linearIndependent.map' J.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).comp e e.injective

theorem full_to_owner29 (z : TripleMarks28 r a b c → ℂ) (i : Fin r)
    (h : FullMotion29 d i z) : OwnerMotion28 d i z := by
  obtain ⟨u,hu,hi⟩ := h
  refine ⟨u,hu,?_⟩
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro f hf
  apply hi f
  have hle : ownLine28 z i ≤ radialSpan28 z :=
    Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self i))
  have hr : (∑ l, f l • component28 z i (u l)) ∈ ownLine28 z i := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (ownLine28 z i).mkQ (∑ l, f l • component28 z i (u l)) = 0
    simpa only [map_sum,map_smul] using hf
  have he := (Submodule.Quotient.mk_eq_zero _).mpr (hle hr)
  change (radialSpan28 z).mkQ (∑ l, f l • component28 z i (u l)) = 0 at he
  simpa only [map_sum,map_smul] using he

theorem full_open29 (z : TripleMarks28 r a b c → ℂ) (i : Fin r)
    (hm : ∀ x, Gale.rankC ((jac28 r a b c).map (eval x)) ≤
      Gale.rankC ((jac28 r a b c).map (eval z)))
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (h : d ≤ finrank ℂ (motion29 z i)) :
    Contact.Generic (FullMotion29 (a := a) (b := b) (c := c) d i) := by
  obtain ⟨u,hu,hi⟩ := (full_iff_rank29 z i).mpr h
  choose w hw hw' using fun l => section_at_max28 _ z hm (u l) (LinearMap.mem_ker.mp (hu l))
  let R : Fin r → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ :=
    fun t j k => X (.inl (t,.inr j)) * X (.inl (t,.inl k))
  let Y : Fin d → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ :=
    fun l j k => X (.inl (i,.inr j)) * w l (i,.inl k) +
      w l (i,.inr (.inl j)) * X (.inl (i,.inl k))
  have er (x) : (fun t => sectionValue28 x (R t)) = Radial25 (x ∘ Sum.inl) := by
    funext t j k
    simp [sectionValue28,R,Radial25]
  have ey (x) (l) : sectionValue28 x (Y l) = component28 x i (eval x ∘ w l) := by
    funext j k
    simp [sectionValue28,Y,component28,pairMap28]
  have ho := lifted_open28 Y R z (by rw [er]; exact hr) (by
    rw [er]
    simp_rw [ey,hw]
    exact hi)
  apply (ho.and (Contact.generic_forall hw')).mono
  rintro x ⟨hx,hx'⟩
  refine ⟨fun l => eval x ∘ w l,fun l => LinearMap.mem_ker.mpr (hx' l),?_⟩
  rw [er] at hx
  simp_rw [ey] at hx
  exact hx

#print axioms full_iff_rank29
#print axioms full_to_owner29
#print axioms full_open29
end
end RectangularH3.FortyEight
