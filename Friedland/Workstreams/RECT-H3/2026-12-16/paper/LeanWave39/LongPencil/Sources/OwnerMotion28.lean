import SelectedY28
import LiftsOpen28

/-! Expose an arbitrary number d of actual independent movements
    against s further labels. Sections are chosen before the s labels. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r s d : ℕ}

def ownLine28 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :=
  Submodule.span ℂ {Radial25 (z ∘ Sum.inl) i}

def OwnerMotion28 (d : ℕ) (i : Fin r) (z : TripleMarks28 r a b c → ℂ) : Prop :=
  ∃ u : Fin d → Vel28 r a b c → ℂ, (∀ l, u l ∈ jacKernel28 z) ∧
    LinearIndependent ℂ (fun l => (ownLine28 z i).mkQ (component28 z i (u l)))

def OwnerChoice28 (d : ℕ) (i : Fin r) (e : Fin s ↪ Fin r)
    (z : TripleMarks28 r a b c → ℂ) : Prop :=
  ∃ u : Fin d → Vel28 r a b c → ℂ, (∀ l, u l ∈ jacKernel28 z) ∧
    LinearIndependent ℂ (fun l => (ownLine28 z i).mkQ (component28 z i (u l))) ∧
    LinearIndependent ℂ ((secondSpace28 (yMark28 z i) (fun l j => u l (i,.inr (.inl j)))).mkQ ∘
      yMark28 z ∘ e)

theorem one_owner28 (hs : Strict a b c) (hfail : ¬ SpanAt a b c) (i : Fin (expected a b c)) :
    Contact.Generic (OwnerMotion28 (a := a) (b := b) (c := c) 1 i) := by
  apply (every_label28 hs hfail).mono
  intro z hz
  obtain ⟨u,hu,he⟩ := hz i
  refine ⟨fun _ => u,fun _ => hu,LinearIndependent.of_subsingleton 0 ?_⟩
  exact fun h => he ((Submodule.Quotient.mk_eq_zero (ownLine28 z i)).mp h)

theorem expose_owner28 (hr : b ≤ r) (hb : s+d+1 ≤ b) (hh : r ≤ a*b)
    (i : Fin r) (hg : Contact.Generic (OwnerMotion28 (a := a) (b := b) (c := c) d i)) :
    ∃ e : Fin s ↪ Fin r, i ∉ Set.range e ∧
      Contact.Generic (OwnerChoice28 (a := a) (b := b) (c := c) d i e) := by
  obtain ⟨z,⟨⟨u,hu,hi⟩,hrz⟩,hm⟩ :=
    ((hg.and (lift_open28 (radial_independent28 hh))).and (max_rank28 (jac28 r a b c))).nonempty
  choose w hw hw' using fun l => section_at_max28 _ z hm (u l) (LinearMap.mem_ker.mp (hu l))
  let R : Unit → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ :=
    fun _ j k => X (.inl (i,.inr j)) * X (.inl (i,.inl k))
  let Y : Fin d → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ :=
    fun l j k => X (.inl (i,.inr j)) * w l (i,.inl k) +
      w l (i,.inr (.inl j)) * X (.inl (i,.inl k))
  have er (x) (q) : sectionValue28 x (R q) = Radial25 (x ∘ Sum.inl) i := by
    funext j k
    simp [sectionValue28,R,Radial25]
  have ey (x) (l) : sectionValue28 x (Y l) = component28 x i (eval x ∘ w l) := by
    funext j k
    simp [sectionValue28,Y,component28,pairMap28]
  have eq (x) : Submodule.span ℂ (Set.range (fun q => sectionValue28 x (R q))) =
      ownLine28 x i := by
    simp_rw [er]
    rw [Set.range_const]
    rfl
  have tr (A B : Submodule ℂ (Fin b → Fin a → ℂ)) (e : A = B) (y : Fin d → Fin b → Fin a → ℂ)
      (h : LinearIndependent ℂ (fun l => A.mkQ (y l))) :
      LinearIndependent ℂ (fun l => B.mkQ (y l)) := by
    subst B
    exact h
  have hli : LinearIndependent ℂ (fun q => sectionValue28 z (R q)) :=
    LinearIndependent.of_subsingleton () (by exact (er z ()).trans_ne (hrz.ne_zero i))
  have ho := lifted_open28 Y R z hli (by
    apply tr _ _ (eq z).symm (fun l => sectionValue28 z (Y l))
    simp_rw [ey,hw]
    exact hi)
  obtain ⟨e,he,he'⟩ := expose_second28 hr hb i (fun l j => w l (i,.inr (.inl j)))
  refine ⟨e,he,((ho.and (Contact.generic_forall hw')).and he').mono ?_⟩
  rintro x ⟨⟨hx,hx'⟩,hv⟩
  have hx := tr _ _ (eq x) (fun l => sectionValue28 x (Y l)) hx
  simp_rw [ey] at hx
  exact ⟨fun l => eval x ∘ w l,fun l => LinearMap.mem_ker.mpr (hx' l),hx,hv⟩

#print axioms one_owner28
#print axioms expose_owner28
end
end RectangularH3.FortyEight
