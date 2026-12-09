import ResearchVerification.Friedland.PairRankOneExclusion

/-! Exact size of the scalar carrier for a repeated-slope group.
The support consists of a square on the unmarked coordinates and
the group, with exactly the group's marked diagonal removed. -/

namespace ResearchVerification.Friedland.PairSupportCardinality

open PairRankOneExclusion PairOwnConormal
open scoped BigOperators

variable {I U R : Type}

abbrev Group (t : I → ℂ) (g : Option I) :=
  {i : I // ∃ j, g=some j ∧ t i=t j}

abbrev Allowed (U : Type) (t : I → ℂ) (g : Option I) :=
  {j : Axis I U // allowed t g j}

abbrev AllowedPair (U : Type) (t : I → ℂ) (g : Option I) :=
  {p : Axis I U × Axis I U // allowed t g p.1 ∧ allowed t g p.2}

def diagonal (t : I → ℂ) (g : Option I) (p : AllowedPair U t g) : Prop :=
  ∃ i : I, p.val=(.inl i,.inl i)

def allowedEquiv (t : I → ℂ) (g : Option I) :
    Allowed U t g ≃ Group t g ⊕ U where
  toFun := fun j => match j with
    | ⟨.inl i,h⟩ => .inl ⟨i,h⟩
    | ⟨.inr u,_⟩ => .inr u
  invFun := fun j => match j with
    | .inl i => ⟨.inl i.val,i.property⟩
    | .inr u => ⟨.inr u, trivial⟩
  left_inv := by
    rintro ⟨i,h⟩
    cases i <;> rfl
  right_inv := by
    intro i
    cases i <;> rfl

def pairEquiv (t : I → ℂ) (g : Option I) :
    AllowedPair U t g ≃ Allowed U t g × Allowed U t g where
  toFun p := (⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2⟩)
  invFun p := ⟨(p.1.val,p.2.val),p.1.property,p.2.property⟩
  left_inv := by rintro ⟨⟨j,k⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨j,hj⟩,⟨k,hk⟩⟩; rfl

def supportEquiv (t : I → ℂ) (g : Option I) :
    Support (U:=U) t g ≃ {p : AllowedPair U t g // ¬diagonal t g p} where
  toFun p := ⟨⟨p.val,p.property.1,p.property.2.1⟩,
    fun ⟨i,hi⟩ => p.property.2.2 i hi⟩
  invFun p := ⟨p.val.val,p.val.property.1,p.val.property.2,
    fun i hi => p.property ⟨i,hi⟩⟩
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

noncomputable def diagEquiv (t : I → ℂ) (g : Option I) :
    Group t g ≃ {p : AllowedPair U t g // diagonal t g p} := by
  let f : Group t g → {p : AllowedPair U t g // diagonal t g p} :=
    fun i => ⟨⟨(.inl i.val,.inl i.val),i.property,i.property⟩,⟨i.val,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    apply Subtype.ext
    have H := congrArg (fun p : {p : AllowedPair U t g // diagonal t g p} =>
      p.val.val.1) h
    exact Sum.inl.inj H
  · intro p
    obtain ⟨i,hi⟩ := p.property
    have ha := p.val.property.1
    rw [hi] at ha
    refine ⟨⟨i,ha⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hi.symm

theorem support_card [Fintype I] [Fintype U] (t : I → ℂ) (g : Option I) :
    Nat.card (Support (U:=U) t g)=
      (Fintype.card U+Nat.card (Group t g))^2-Nat.card (Group t g) := by
  classical
  let : Fintype (Group t g) := Fintype.ofFinite _
  let : Fintype (Allowed U t g) := Fintype.ofFinite _
  let : Fintype (AllowedPair U t g) := Fintype.ofFinite _
  let : Fintype (Support (U:=U) t g) := Fintype.ofFinite _
  let : Fintype {p : AllowedPair U t g // diagonal t g p} := Fintype.ofFinite _
  let : Fintype {p : AllowedPair U t g // ¬diagonal t g p} := Fintype.ofFinite _
  have ha := Fintype.card_congr (allowedEquiv (U:=U) t g)
  rw [Fintype.card_sum] at ha
  have hp := Fintype.card_congr (pairEquiv (U:=U) t g)
  rw [Fintype.card_prod,ha] at hp
  have hd := Fintype.card_congr (diagEquiv (U:=U) t g)
  have h := Fintype.card_congr (supportEquiv (U:=U) t g)
  rw [Fintype.card_subtype_compl (diagonal t g),hp,← hd] at h
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,h]
  rw [add_comm (Fintype.card U),pow_two]

/-- The carrier count increases with the repeated-slope group size,
including the empty group for first directions not equal to any mark. -/
theorem support_size_monotone (u : ℕ) : Monotone (fun g : ℕ => (u+g)^2-g) := by
  apply monotone_nat_of_le_succ
  intro g
  have H : (u+(g+1))^2=(u+g)^2+2*(u+g)+1 := by ring
  rw [H]
  omega

theorem scalar_gate [Fintype I] [Fintype U] [Fintype R]
    (t : I → ℂ) (G : ℕ)
    (hgroup : ∀ g : Option I,Nat.card (Group t g) ≤ G)
    (hbudget : (Fintype.card U+G)^2-G ≤ Fintype.card R) :
    ∃ Y Z : R → Axis I U → ℂ,
      ∀ (F : Tensor I U) (a b : ℂ) (Q : Axis I U × Axis I U → ℂ),
        Conditions t F → (a ≠ 0 ∨ b ≠ 0) →
        (∀ j k,F (0,j,k)=a*Q (j,k)) →
        (∀ j k,F (1,j,k)=b*Q (j,k)) →
        (∀ r s,(∑ p : Axis I U × Axis I U,F (s,p.1,p.2)*Y r p.1*Z r p.2)=0) →
        Q=0 := by
  apply exists_no_rank_one t
  intro g
  rw [support_card]
  exact ((support_size_monotone (Fintype.card U)) (hgroup g)).trans hbudget

#print axioms support_card
#print axioms scalar_gate

end ResearchVerification.Friedland.PairSupportCardinality
