import WordMovement31

/-! Local-plane selection can be applied to the moving space of a
    single word. It is enough to have equivariance, polynomial equations
    on a common open and containment of the radial span. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {r a b c d : ℕ}

structure SymmetricPlanes31 (r a b c : ℕ) where
  space : (TripleMarks28 r a b c → ℂ) → Submodule ℂ (Pair31 a b)
  radial : ∀ z, radialSpan28 z ≤ space z
  stable : ∀ z τ, space (z ∘ moveTriples28 a b c τ) ≤ space z
  equations : ∃ F : Eqns30 r a b c, Contact.Generic
    (fun z => LinearMap.ker (sectionMap28 z F) = space z)

def SymmetricPlanes31.fiber (B : SymmetricPlanes31 r a b c)
    (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :=
  tangentQ31 z i ⊓ (B.space z).map (radialSpan28 z).mkQ

def word_family31 (u : KernelWord31 r a b c) (hs : WordSym31 u) :
    SymmetricPlanes31 r a b c :=
  ⟨wordSpace31 u,fun _ => le_sup_left,word_stable31 u hs,word_equations31 u⟩

theorem fiber_lifts31 (S : SymmetricPlanes31 r a b c)
    (z : TripleMarks28 r a b c → ℂ) (i : Fin r)
    (hd : d ≤ finrank ℂ (S.fiber z i)) :
    ∃ v : Fin d → Fin a ⊕ Fin b → ℂ,
      (∀ l, component28 z i (packLocal30 r c (v l)) ∈ S.space z) ∧
      LinearIndependent ℂ (fun l =>
        (radialSpan28 z).mkQ (component28 z i (packLocal30 r c (v l)))) := by
  let J := S.fiber z i
  let B := Module.finBasis ℂ J
  let e := Fin.castLEEmb hd
  have hk (l : Fin d) : ∃ v : Fin a ⊕ Fin b → ℂ,
      component28 z i (packLocal30 r c v) ∈ S.space z ∧
      (radialSpan28 z).mkQ (component28 z i (packLocal30 r c v)) = (B (e l)).val := by
    obtain ⟨⟨_,⟨⟨x,y⟩,rfl⟩,he⟩,hs⟩ := (B (e l)).property
    refine ⟨Sum.elim x y,?_,he⟩
    let Q := radialSpan28 z
    have h : pairMap28 (z ∘ Sum.inl) i (x,y) ∈ ((S.space z).map Q.mkQ).comap Q.mkQ :=
      Submodule.mem_comap.mpr (by rw [he]; exact hs)
    rw [Submodule.comap_map_mkQ,sup_of_le_right (S.radial z)] at h
    exact h
  choose v hv he using hk
  refine ⟨v,hv,?_⟩
  simp_rw [he]
  exact (B.linearIndependent.map' J.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).comp e e.injective

def FiberSection31 (S : SymmetricPlanes31 r a b c)
    (i : Fin r) (w : SectionList30 r a b c d)
    (z : TripleMarks28 r a b c → ℂ) : Prop :=
  (∀ l, component28 z i (localValue30 w z l) ∈ S.space z) ∧
    LinearIndependent ℂ (fun l =>
      (radialSpan28 z).mkQ (component28 z i (localValue30 w z l)))

theorem fiber_sections31 (S : SymmetricPlanes31 r a b c)
    (hr : r ≤ a*b) (i : Fin r)
    (hd : Contact.Generic (fun z => d ≤ finrank ℂ (S.fiber z i))) :
    ∃ w : SectionList30 r a b c d, Contact.Generic (FiberSection31 S i w) := by
  obtain ⟨F,hF⟩ := S.equations
  obtain ⟨z,⟨⟨hz,hf⟩,hR⟩,hm⟩ := (((hd.and hF).and
    (lift_open28 (radial_independent28 hr))).and (max_rank28 (localEq30 F i))).nonempty
  obtain ⟨v,hu,hi⟩ := fiber_lifts31 S z i hz
  have hv (l) : ((localEq30 F i).map (eval z)).mulVec (v l) = 0 := by
    rw [local_equation30,← LinearMap.mem_ker,hf]
    exact hu l
  choose w hw hw' using fun l => section_at_max28 _ z hm _ (hv l)
  let R := radPoly31 a b c (r:=r)
  let Y : Fin d → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ :=
    fun l j k => X (.inl (i,.inr j)) * w l (.inl k) +
      w l (.inr j) * X (.inl (i,.inl k))
  have er (x) : (fun t => sectionValue28 x (R t)) = Radial25 (x ∘ Sum.inl) :=
    funext (rad_value31 x)
  have ey (x) (l) : sectionValue28 x (Y l) = component28 x i (packLocal30 r c (eval x ∘ w l)) := by
    funext j k
    simp [sectionValue28,Y,component28,pairMap28,packLocal30]
  have ho := lifted_open28 Y R z (by rw [er]; exact hR) (by
    rw [er]
    simp_rw [ey,hw]
    exact hi)
  refine ⟨w,((ho.and (Contact.generic_forall hw')).and hF).mono ?_⟩
  rintro x ⟨⟨hx,hx'⟩,hfx⟩
  constructor
  · intro l
    rw [← hfx,LinearMap.mem_ker]
    exact (local_equation30 F i x _).symm.trans (hx' l)
  · rw [er] at hx
    simp_rw [ey] at hx
    exact hx

#print axioms fiber_lifts31
#print axioms fiber_sections31
end
end RectangularH3.FortyEight

/-! Select directions from the entire intersection plane, not just
    directions occurring as projections of actual kernel vectors.
    The simultaneous independence is modulo the selected radials. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r N d s p : ℕ}

def SymChoice31 (S : SymmetricPlanes31 r a b c) (d : ℕ) (i : Fin r) (e : Fin s ↪ Fin r)
    (z : TripleMarks28 r a b c → ℂ) : Prop :=
  ∃ u : Fin d → Vel28 r a b c → ℂ, (∀ l, component28 z i (u l) ∈ S.space z) ∧
    LinearIndependent ℂ (fun l => (radialSpan28 z).mkQ (component28 z i (u l))) ∧
    LinearIndependent ℂ ((secondSpace28 (yMark28 z i) (fun l j => u l (i,.inr (.inl j)))).mkQ ∘
      yMark28 z ∘ e)

theorem sym_reindex31 (S : SymmetricPlanes31 r a b c) (i : Fin r) (e f : Fin s ↪ Fin r)
    (he : i ∉ Set.range e) (hf : i ∉ Set.range f)
    (hg : Contact.Generic (SymChoice31 S d i e)) :
    Contact.Generic (SymChoice31 S d i f) := by
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair _ _ (append_injective28 i e he)
    (append_injective28 i f hf)
  have hfix : τ i = i := hτ (.inl ())
  have ht (l) : τ (e l) = f l := hτ (.inr l)
  apply (OneSided.generic_reindex (moveTriples28 a b c τ) _ hg).mono
  rintro z ⟨u,hu,hi,hv⟩
  have ee (l) : component28 (z ∘ moveTriples28 a b c τ) i (u l) =
      component28 z i (u l) := by
    funext j k
    simp [component28,pairMap28,moveTriples28,hfix]
  have ey : yMark28 (z ∘ moveTriples28 a b c τ) ∘ e = yMark28 z ∘ f := by
    funext l j
    simp [yMark28,moveTriples28,ht]
  have ey' : yMark28 (z ∘ moveTriples28 a b c τ) i = yMark28 z i := by
    funext j
    simp [yMark28,moveTriples28,hfix]
  refine ⟨u,?_,?_,?_⟩
  · intro l
    rw [← ee]
    exact S.stable z τ (hu l)
  · simp_rw [ee] at hi
    rw [move_radials29] at hi
    exact hi
  · rw [ey,ey'] at hv
    exact hv

theorem sym_choice31 (S : SymmetricPlanes31 r a b c) (hr : b ≤ r) (hh : r ≤ a*b) (hb : s+d+1 ≤ b)
    (i : Fin r) (f : Fin s ↪ Fin r) (hf : i ∉ Set.range f)
    (hd : Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      d ≤ finrank ℂ (S.fiber z i))) :
    Contact.Generic (SymChoice31 S d i f) := by
  obtain ⟨w,hw⟩ := fiber_sections31 S hh i hd
  obtain ⟨e,he,hg⟩ := expose_second28 hr hb i (fun l j => w l (.inr j))
  apply sym_reindex31 S i e f he hf
  exact (hw.and hg).mono fun x h => ⟨localValue30 w x,h.1.1,h.1.2,h.2⟩

def symJoint31 (S : SymmetricPlanes31 r a b c) (d : ℕ) (out : Fin N ↪ Fin r) (t : Fin p ↪ Fin r)
    (z : TripleMarks28 r a b c → ℂ) : Prop :=
  ∃ u : Fin p → Fin d → Vel28 r a b c → ℂ,
    (∀ i l, component28 z (t i) (u i l) ∈ S.space z) ∧
    LinearIndependent ℂ (fun l : Fin p × Fin d =>
      (selectedRadials28 out (z ∘ Sum.inl)).mkQ (component28 z (t l.1) (u l.1 l.2)))

theorem sym_joint31 (S : SymmetricPlanes31 (expected a b c) a b c) (hs : Strict a b c) (hp : p ≤ a) (hb : p+d ≤ b)
    (t : Fin p ↪ Fin (expected a b c)) (out : Fin N ↪ Fin (expected a b c))
    (ho : (Set.range out)ᶜ = Set.range t)
    (hg : Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      ∀ i, d ≤ finrank ℂ (S.fiber z i))) :
    Contact.Generic (symJoint31 S d out t) := by
  have hr := (hs.ordered₂.trans (strict_labels28 hs)).le
  have hh := (expected_pos_lt_product hs).2.le
  have hc := Contact.generic_forall (fun j : Fin p => sym_choice31 S hr hh
    (by have := j.isLt;omega : p-1+d+1 ≤ b) (t j) (others28 t j)
    (others_ne28 t j) (hg.mono fun _ h => h (t j)))
  apply ((owner_marks28 t hp (by omega : p ≤ b)).and hc).mono
  rintro z ⟨⟨hx,hy⟩,h⟩
  choose u hu hi hv using h
  refine ⟨u,hu,?_⟩
  rw [Fintype.linearIndependent_iff]
  rintro f hf ⟨i,l⟩
  let A := fun j => ∑ k, f (j,k) • u j k
  have hl := fun j => owner_line28 t z j (u j) (fun k => f (j,k)) (hv j)
  have hm : (∑ j, component28 z (t j) (A j)) ∈
      Submodule.span ℂ (Set.range (Radial25 (z ∘ Sum.inl) ∘ t)) := by
    rw [Set.range_comp,← ho]
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (selectedRadials28 out (z ∘ Sum.inl)).mkQ (∑ j, component28 z (t j) (A j)) = 0
    rw [Fintype.sum_prod_type] at hf
    simp only [A,map_sum,map_smul]
    exact hf
  have he := combined_radial28 t z hx hy A hl hm i
  have hle : ownLine28 z (t i) ≤ radialSpan28 z :=
    Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
  have he' := (Submodule.Quotient.mk_eq_zero (radialSpan28 z)).mpr (hle he)
  change (radialSpan28 z).mkQ (component28 z (t i) (A i)) = 0 at he'
  simp only [A,map_sum,map_smul] at he'
  exact Fintype.linearIndependent_iff.mp (hi i) (fun k => f (i,k)) he' l

#print axioms sym_reindex31
#print axioms sym_choice31
#print axioms sym_joint31
end
end RectangularH3.FortyEight
