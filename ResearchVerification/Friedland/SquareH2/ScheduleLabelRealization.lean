import ResearchVerification.Friedland.PairSupportCardinality

/-! Actual labels for the grouped square proof. Each original point
is a pair of a globally unique group identifier and a label in
that group's finite fiber. A receiver slope depends only on the
group; the sender scale depends injectively on the full point.
The ordered equal-slope off-diagonal count is the original
carry, not an independently specified dimension. -/

namespace ResearchVerification.Friedland.SquareH2.ScheduleLabelRealization

open scoped BigOperators Classical
open PairOwnConormal

variable {G R K O : Type} {L : O → Type}

noncomputable def code (T : Type) [Fintype T] (t : T) : ℂ :=
  ((Fintype.equivFin T t).val : ℂ)

theorem code_injective (T : Type) [Fintype T] :
    Function.Injective (code T) := by
  intro i j h
  apply (Fintype.equivFin T).injective
  apply Fin.ext
  exact Nat.cast_injective h

abbrev Points (g : G → ℕ) := Σ b : G,Fin (g b)

noncomputable def slopes [Fintype G] (g : G → ℕ) (i : Points g) : ℂ :=
  code G i.1

theorem slope_eq [Fintype G] (g : G → ℕ) (i j : Points g) :
    slopes g i=slopes g j ↔ i.1=j.1 := by
  constructor
  · intro h
    exact code_injective G (show code G i.1=code G j.1 from h)
  · intro h
    exact congrArg (code G) h

/-- The actual points in one slope fiber have exactly the
prescribed group size, including the case of empty groups. -/
noncomputable def fiberEquiv [Fintype G] (g : G → ℕ) (i : Points g) :
    Fin (g i.1) ≃ PairSupportCardinality.Group (slopes g) (some i) :=
  Equiv.ofBijective
    (fun j => ⟨⟨i.1,j⟩,i,rfl,(slope_eq g _ _).mpr rfl⟩) (by
      constructor
      · intro a b h
        have H := congrArg Subtype.val h
        exact (Sigma.mk.inj_iff.mp H).2.eq
      · rintro ⟨⟨j,a⟩,k,hk,hs⟩
        have he : k=i := Option.some.inj hk.symm
        subst k
        have hj : j=i.1 := (slope_eq g _ _).mp hs
        subst j
        exact ⟨a,rfl⟩)

theorem fiber_bound [Fintype G] (g : G → ℕ) (B : ℕ)
    (hB : ∀ i,g i ≤ B) (s : Option (Points g)) :
    Nat.card (PairSupportCardinality.Group (slopes g) s) ≤ B := by
  classical
  cases s with
  | none =>
    let : IsEmpty (PairSupportCardinality.Group (slopes g) none) :=
      ⟨fun i => by obtain ⟨j,hj,_⟩ := i.property; cases hj⟩
    simp
  | some i =>
    rw [← Nat.card_congr (fiberEquiv g i),Nat.card_fin]
    exact hB i.1

/-- Ordered unequal labels in the same actual group. -/
abbrev Off (g : G → ℕ) (s : G) :=
  {p : Fin (g s) × Fin (g s) // p.1 ≠ p.2}

noncomputable def sameEquiv [Fintype G] (g : G → ℕ) :
    (Σ s : G,Off g s) ≃ Same (slopes g) :=
  Equiv.ofBijective
    (fun a => ⟨(⟨a.1,a.2.val.1⟩,⟨a.1,a.2.val.2⟩),
      fun h => a.2.property (Sigma.mk.inj_iff.mp h).2.eq,
      (slope_eq g _ _).mpr rfl⟩) (by
      constructor
      · rintro ⟨s,⟨⟨i,j⟩,hij⟩⟩ ⟨t,⟨⟨k,l⟩,hkl⟩⟩ H
        have h := congrArg Subtype.val H
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        have hs : s=t := congrArg Sigma.fst h₁
        subst t
        have hi : i=k := (Sigma.mk.inj_iff.mp h₁).2.eq
        have hj : j=l := (Sigma.mk.inj_iff.mp h₂).2.eq
        subst k
        subst l
        rfl
      · rintro ⟨⟨⟨s,i⟩,⟨t,j⟩⟩,hn,he⟩
        have hs : s=t := (slope_eq g _ _).mp he
        subst t
        refine ⟨⟨s,⟨(i,j),?_⟩⟩,rfl⟩
        intro h
        change i=j at h
        exact hn (by subst j; rfl))

theorem off_card (g : G → ℕ) (s : G) :
    Nat.card (Off g s)=g s*(g s-1) := by
  classical
  let e : (Σ i : Fin (g s),{j : Fin (g s) // j ≠ i}) ≃ Off g s := {
    toFun := fun a => ⟨(a.1,a.2.val),Ne.symm a.2.property⟩
    invFun := fun a => ⟨a.val.1,⟨a.val.2,Ne.symm a.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← Nat.card_congr e,Nat.card_sigma]
  have h (i : Fin (g s)) : Nat.card {j : Fin (g s) // j ≠ i}=g s-1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
      Fintype.card_subtype_eq,Fintype.card_fin]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  simp

/-- Exact carry identity on the own mark labels. -/
theorem same_card [Fintype G] (g : G → ℕ) :
    Nat.card (Same (slopes g))=∑ s,g s*(g s-1) := by
  rw [← Nat.card_congr (sameEquiv g),Nat.card_sigma]
  simp only [off_card]

/-- Reindexing the own points does not change their actual
slope multiplicities or ordered equal-slope pairs. -/
def sameReindex (e : K ≃ R) (t : R → ℂ) :
    Same (t ∘ e) ≃ Same t where
  toFun a := ⟨(e a.val.1,e a.val.2),fun h => a.property.1 (e.injective h),a.property.2⟩
  invFun a := ⟨(e.symm a.val.1,e.symm a.val.2),
    fun h => a.property.1 (e.symm.injective h),by
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using a.property.2⟩
  left_inv := by intro a; apply Subtype.ext; simp
  right_inv := by intro a; apply Subtype.ext; simp

noncomputable def groupReindex (e : K ≃ R) (t : R → ℂ) (s : Option K) :
    PairSupportCardinality.Group (t ∘ e) s ≃
      PairSupportCardinality.Group t (s.map e) where
  toFun a := ⟨e a.val,by
    obtain ⟨j,hj,ht⟩ := a.property
    exact ⟨e j,by rw [hj]; rfl,ht⟩⟩
  invFun a := ⟨e.symm a.val,by
    obtain ⟨j,hj,ht⟩ := a.property
    cases s with
    | none => simp at hj
    | some i =>
      have he : e i=j := Option.some.inj hj
      refine ⟨i,rfl,?_⟩
      change t (e (e.symm a.val))=t (e i)
      rw [Equiv.apply_symm_apply,he]
      exact ht⟩
  left_inv := by intro a; apply Subtype.ext; simp
  right_inv := by intro a; apply Subtype.ext; simp

/-- Global first-block owner and group of a literal point. -/
def owner (b : G → ℕ) (g : G → ℕ) (i : Points g) : ℕ := b i.1

abbrev OwnGroup (b : G → ℕ) (i : ℕ) := {s : G // b s=i}
abbrev OutGroup (b g : G → ℕ) (i : ℕ) :=
  {s : G // b s=i+1 ∧ 2 ≤ g s}

abbrev Own (b g : G → ℕ) (i : ℕ) := Points (fun s : OwnGroup b i => g s.val)
abbrev Out (b g : G → ℕ) (i : ℕ) := Points (fun s : OutGroup b g i => g s.val)
abbrev Rest (b g : G → ℕ) (i : ℕ) :=
  {s : Points g // b s.1 ≠ i ∧ ¬(b s.1=i+1 ∧ 2 ≤ g s.1)}

def ownEmbed (b g : G → ℕ) (i : ℕ) : Own b g i ↪ Points g where
  toFun a := ⟨a.1.val,a.2⟩
  inj' := by
    rintro ⟨s,j⟩ ⟨t,k⟩ h
    have he : s=t := Subtype.ext (congrArg Sigma.fst h)
    subst t
    have H : j=k := (Sigma.mk.inj_iff.mp h).2.eq
    subst k
    rfl

def outEmbed (b g : G → ℕ) (i : ℕ) : Out b g i ↪ Points g where
  toFun a := ⟨a.1.val,a.2⟩
  inj' := by
    rintro ⟨s,j⟩ ⟨t,k⟩ h
    have he : s=t := Subtype.ext (congrArg Sigma.fst h)
    subst t
    have H : j=k := (Sigma.mk.inj_iff.mp h).2.eq
    subst k
    rfl

/-- Partition every actual original point exactly once into own,
outgoing, and other external labels. No padded point is added. -/
noncomputable def partition (b g : G → ℕ) (i : ℕ) :
    Own b g i ⊕ (Rest b g i ⊕ Out b g i) ≃ Points g where
  toFun := Sum.elim (ownEmbed b g i) (Sum.elim Subtype.val (outEmbed b g i))
  invFun a := if h : b a.1=i then .inl ⟨⟨a.1,h⟩,a.2⟩
    else if h' : b a.1=i+1 ∧ 2 ≤ g a.1 then .inr (.inr ⟨⟨a.1,h'⟩,a.2⟩)
    else .inr (.inl ⟨a,h,h'⟩)
  left_inv := by
    rintro (a|a|a)
    · rcases a with ⟨⟨j,hj⟩,t⟩
      change (if h : b j=i then Sum.inl ⟨⟨j,h⟩,t⟩ else
        if h' : b j=i+1 ∧ 2≤g j then Sum.inr (Sum.inr ⟨⟨j,h'⟩,t⟩)
        else Sum.inr (Sum.inl ⟨⟨j,t⟩,h,h'⟩) :
          Own b g i ⊕ (Rest b g i ⊕ Out b g i))=_
      rw [dif_pos hj]
    · simp [a.property.1,a.property.2]
    · rcases a with ⟨⟨j,hj⟩,t⟩
      have hn : b j≠i := by have H := hj.1; omega
      change (if h : b j=i then Sum.inl ⟨⟨j,h⟩,t⟩ else
        if h' : b j=i+1 ∧ 2≤g j then Sum.inr (Sum.inr ⟨⟨j,h'⟩,t⟩)
        else Sum.inr (Sum.inl ⟨⟨j,t⟩,h,h'⟩) :
          Own b g i ⊕ (Rest b g i ⊕ Out b g i))=_
      rw [dif_neg hn,dif_pos hj]
  right_inv := by
    intro a
    dsimp only
    split_ifs <;> rfl

theorem count_partition [Fintype G] (b g : G → ℕ) (i : ℕ) :
    Nat.card (Rest b g i)=Nat.card (Points g)-Nat.card (Own b g i)-Nat.card (Out b g i) := by
  have H := Nat.card_congr (partition b g i)
  rw [Nat.card_sum,Nat.card_sum] at H
  omega

theorem own_owner (b g : G → ℕ) (i : ℕ) (a : Own b g i) :
    owner b g (ownEmbed b g i a)=i := a.1.property

theorem out_owner (b g : G → ℕ) (i : ℕ) (a : Out b g i) :
    owner b g (outEmbed b g i a)=i+1 := a.1.property.1

#print axioms same_card
#print axioms fiber_bound
#print axioms partition
#print axioms count_partition

end ResearchVerification.Friedland.SquareH2.ScheduleLabelRealization
