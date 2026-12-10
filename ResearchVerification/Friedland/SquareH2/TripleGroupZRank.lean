import ResearchVerification.Friedland.SquareH2.TripleGroupRelations

/-! Telescope the actual sequential row-span increments. Each
receiver z_i has g sender rows and its two extra own rows.
At stage t only rows belonging to labels <=t are introduced.
The total deficit counted by the triple y-chart equals exactly
g(g+2) minus the sum of the final actual z ranks. -/

namespace ResearchVerification.Friedland.SquareH2.TripleGroupZRank

open Matrix TripleGroupRelations RowSpanIncrement
open scoped BigOperators

variable {g : ℕ} {I J : Type}

def active (i : Fin g) (s : ℕ) (a : Ref g) : Prop :=
  a.1.val < s ∧ (a.2=0 ∨ a.1=i)

noncomputable def prefixSpace [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (i : Fin g) (s : ℕ) :
    Submodule ℂ (I → ℂ) :=
  Submodule.span ℂ (Set.range (fun a : {a : Ref g // active i s a} =>
    TripleGroupRelations.row F y a.val))

noncomputable def prefixRank [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (i : Fin g) (s : ℕ) :
    ℕ := Module.finrank ℂ (prefixSpace F y i s)

theorem prefix_mono [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (i : Fin g) : Monotone (prefixSpace F y i) := by
  intro a b hab
  apply Submodule.span_mono
  rintro _ ⟨t,rfl⟩
  exact ⟨⟨t.val,lt_of_lt_of_le t.property.1 hab,t.property.2⟩,rfl⟩

theorem prefix_zero [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (i : Fin g) : prefixSpace F y i 0=⊥ := by
  have H : Set.range (fun a : {a : Ref g // active i 0 a} =>
      TripleGroupRelations.row F y a.val)=∅ := by
    ext v
    constructor
    · rintro ⟨a,_⟩
      exact False.elim (Nat.not_lt_zero _ a.property.1)
    · simp
  unfold prefixSpace
  rw [H,Submodule.span_empty]

theorem rank_mono [Fintype I] [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (i : Fin g) : Monotone (prefixRank F y i) :=
  fun _ _ h => Submodule.finrank_mono (prefix_mono F y i h)

theorem old_active (i t : Fin g) (a : Ref g) :
    (∃ b : Old t i,oldRef t i b=a) ↔ active i t.val a := by
  classical
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨oldRef_lt t i b,?_⟩
    rcases b with b|b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro ⟨ha,hd⟩
    rcases a with ⟨j,l⟩
    change j.val < t.val at ha
    change l=0 ∨ j=i at hd
    rcases hd with hl|hi
    · subst l
      refine ⟨.inl ⟨j.val,ha⟩,?_⟩
      apply Prod.ext
      · exact Fin.ext rfl
      · rfl
    · subst j
      by_cases hz : l=0
      · refine ⟨.inl ⟨i.val,ha⟩,?_⟩
        simp [oldRef,hz]
      · have hit : i < t := ha
        have hl : 0 < l.val := by
          by_contra! H
          exact hz (Fin.ext (by omega))
        let b : Fin (if i < t then 2 else 0) :=
          ⟨l.val-1,by simp [hit]; omega⟩
        refine ⟨.inr b,?_⟩
        apply Prod.ext
        · rfl
        · apply Fin.ext
          change l.val-1+1=l.val
          omega

theorem new_active (i t : Fin g) (a : Ref g) :
    (∃ b : New t i,newRef t i b=a) ↔
      a.1=t ∧ (a.2=0 ∨ t=i) := by
  classical
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨rfl,?_⟩
    by_cases h : i=t
    · exact Or.inr h.symm
    · left
      apply Fin.ext
      have hb := b.isLt
      change b.val < (if i=t then 3 else 1) at hb
      have h1 : (if i=t then 3 else 1 : ℕ)=1 := if_neg h
      change b.val=0
      omega
  · rintro ⟨ht,hl⟩
    rcases a with ⟨j,l⟩
    change j=t at ht
    subst j
    have hb : l.val < (if i=t then 3 else 1) := by
      change l=0 ∨ t=i at hl
      rcases hl with hl|ht
      · subst l
        by_cases hi : i=t <;> simp [hi]
      · subst t
        change l.val < 3
        exact l.isLt
    refine ⟨⟨l.val,hb⟩,?_⟩
    apply Prod.ext
    · rfl
    · exact Fin.ext rfl

theorem old_span_eq [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (t i : Fin g) :
    oldSpan (fun a : Old t i => TripleGroupRelations.row F y (oldRef t i a))=
      prefixSpace F y i t.val := by
  unfold oldSpan prefixSpace
  congr 1
  ext v
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨⟨oldRef t i b,(old_active i t _).mp ⟨b,rfl⟩⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := (old_active i t a.val).mpr a.property
    exact ⟨b,congrArg (TripleGroupRelations.row F y) hb⟩

theorem total_span_eq [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (t i : Fin g) :
    totalSpan (fun a : Old t i => TripleGroupRelations.row F y (oldRef t i a))
      (fun a : New t i => TripleGroupRelations.row F y (newRef t i a))=
      prefixSpace F y i (t.val+1) := by
  unfold totalSpan prefixSpace
  congr 1
  ext v
  constructor
  · rintro ⟨b,rfl⟩
    rcases b with b|b
    · have h := (old_active i t _).mp ⟨b,rfl⟩
      exact ⟨⟨oldRef t i b,lt_trans h.1 (Nat.lt_succ_self _),h.2⟩,rfl⟩
    · have h := (new_active i t _).mp ⟨b,rfl⟩
      refine ⟨⟨newRef t i b,?_,?_⟩,rfl⟩
      · rw [h.1]
        omega
      · rcases h.2 with h0|he
        · exact Or.inl h0
        · exact Or.inr (h.1.trans he)
  · rintro ⟨a,rfl⟩
    by_cases h : a.val.1.val < t.val
    · obtain ⟨b,hb⟩ := (old_active i t a.val).mpr ⟨h,a.property.2⟩
      exact ⟨.inl b,congrArg (TripleGroupRelations.row F y) hb⟩
    · have he : a.val.1=t := by
        apply Fin.ext
        have hh := a.property.1
        omega
      obtain ⟨b,hb⟩ := (new_active i t a.val).mpr
        ⟨he,a.property.2.imp id (fun ht => he.symm.trans ht)⟩
      exact ⟨.inr b,congrArg (TripleGroupRelations.row F y) hb⟩

abbrev Row (g : ℕ) := Fin g ⊕ Fin 2

def finalRef (i : Fin g) (a : Row g) : Ref g :=
  a.elim (fun t => (t,0)) (fun t => (i,⟨t.val+1,by omega⟩))

noncomputable def finalRows [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (i : Fin g) : Matrix (Row g) I ℂ :=
  fun a => TripleGroupRelations.row F y (finalRef i a)

theorem final_span_eq [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (i : Fin g) :
    Submodule.span ℂ (Set.range (finalRows F y i).row)=prefixSpace F y i g := by
  unfold prefixSpace
  congr 1
  ext v
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨⟨finalRef i a,?_,?_⟩,rfl⟩
    · exact (finalRef i a).1.isLt
    · cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro ⟨a,rfl⟩
    rcases ha : a.val with ⟨t,l⟩
    have hd : l=0 ∨ t=i := by
      have H := a.property.2
      rwa [ha] at H
    rcases hd with hz|hi
    · refine ⟨.inl t,?_⟩
      change TripleGroupRelations.row F y (t,0)=TripleGroupRelations.row F y a.val
      rw [ha,hz]
    · subst t
      by_cases hz : l=0
      · refine ⟨.inl i,?_⟩
        change TripleGroupRelations.row F y (i,0)=TripleGroupRelations.row F y a.val
        rw [ha,hz]
      · let b : Fin 2 := ⟨l.val-1,by have H := l.isLt; omega⟩
        have hpos : 0 < l.val := by
          by_contra! H
          exact hz (Fin.ext (by omega))
        refine ⟨.inr b,?_⟩
        change TripleGroupRelations.row F y (finalRef i (.inr b))=TripleGroupRelations.row F y a.val
        rw [ha]
        congr 1
        apply Prod.ext
        · rfl
        · apply Fin.ext
          change l.val-1+1=l.val
          omega

theorem telescope (r : ℕ → ℕ) (h : Monotone r) (n : ℕ) :
    r 0+(∑ j ∈ Finset.range n,(r (j+1)-r j))=r n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← Nat.add_assoc,ih]
    have H : r n ≤ r (n+1) := h (Nat.le_succ n)
    change r n+(r (n+1)-r n)=r (n+1)
    omega

/-- Exact total deficit for one receiver z_i. -/
theorem receiver_loss [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (i : Fin g) :
    (∑ t : Fin g,loss F y t i)+(finalRows F y i).rank=g+2 := by
  classical
  let r := prefixRank F y i
  have hzero : r 0=0 := by
    simp [r,prefixRank,prefix_zero]
  have hsum : (∑ t : Fin g,(r (t.val+1)-r t.val))=r g := by
    have H := telescope r (rank_mono F y i) g
    rw [hzero,zero_add] at H
    rw [Finset.sum_fin_eq_sum_range]
    calc
      _ = ∑ j ∈ Finset.range g,(r (j+1)-r j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [dif_pos (Finset.mem_range.mp hj)]
      _ = r g := H
  have hfinal : (finalRows F y i).rank=r g := by
    rw [Matrix.rank_eq_finrank_span_row,final_span_eq]
    rfl
  have hstep (t : Fin g) : loss F y t i+(r (t.val+1)-r t.val)=
      if i=t then 3 else 1 := by
    have H := increment_le (fun a : Old t i => TripleGroupRelations.row F y (oldRef t i a))
      (fun a : New t i => TripleGroupRelations.row F y (newRef t i a))
    unfold loss
    rw [Fintype.card_fin] at H ⊢
    unfold increment at H ⊢
    rw [old_span_eq,total_span_eq] at H ⊢
    change ((if i=t then 3 else 1)-(r (t.val+1)-r t.val))+
      (r (t.val+1)-r t.val)=_
    exact Nat.sub_add_cancel H
  have hsum' :
      (∑ t : Fin g,(loss F y t i+(r (t.val+1)-r t.val)))=
        ∑ t : Fin g,if i=t then 3 else 1 :=
    Finset.sum_congr rfl (fun t _ => hstep t)
  rw [Finset.sum_add_distrib,hsum,← hfinal] at hsum'
  rw [hsum']
  have H (t : Fin g) : (if i=t then 3 else 1)=1+if i=t then 2 else 0 := by
    split_ifs <;> omega
  simp_rw [H]
  rw [Finset.sum_add_distrib]
  simp

/-- The exact aggregate identity used by the final group chart.
Every missing row has already been paid for in the y budget. -/
theorem total_loss [Fintype I] [Fintype J]
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) :
    (∑ t : Fin g,stepLoss F y t)+(∑ i : Fin g,(finalRows F y i).rank)=
      g*(g+2) := by
  unfold stepLoss
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  simp only [receiver_loss,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

#print axioms old_span_eq
#print axioms total_span_eq
#print axioms receiver_loss
#print axioms total_loss

end ResearchVerification.Friedland.SquareH2.TripleGroupZRank
