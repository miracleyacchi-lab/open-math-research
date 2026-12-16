import PacketReceiverCells

namespace RectangularH3.Packet.VariableReceiver
open scoped BigOperators

noncomputable section
variable {P : Type*}

def plainStep {m : ℕ} (i : Fin (m+2)) : Fin (m+2) :=
  if i.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩

theorem plainStep_ne {m : ℕ} (i : Fin (m+2)) : plainStep i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  unfold plainStep at he
  split_ifs at he <;> simp at he <;> omega

/-- M ordinary diagonals and M crossed plain-star products. -/
def plainEdges (m : ℕ) : (Fin (m+2) ⊕ Fin (m+2)) ↪ Fin (m+2) × Fin (m+2) where
  toFun := Sum.elim (fun i => (i,i)) (fun i => (plainStep i,i))
  inj' := by
    intro i j h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl h₂
    · exact (plainStep_ne j (h₁.symm.trans h₂)).elim
    · exact (plainStep_ne i (h₁.trans h₂.symm)).elim
    · exact congrArg Sum.inr h₂

def star {m : ℕ} (p : Bool × Fin (m+1)) : Fin (m+2) × Fin (m+2) :=
  if p.1 then (0,p.2.succ) else (p.2.succ,0)

theorem star_ne {m : ℕ} (p : Bool × Fin (m+1)) : (star p).1 ≠ (star p).2 := by
  rcases p with ⟨p,i⟩
  cases p <;> simp [star,eq_comm]

theorem star_inj {m : ℕ} : Function.Injective (@star m) := by
  rintro ⟨b,i⟩ ⟨b',i'⟩ h
  cases b <;> cases b' <;> simp [star,eq_comm] at h ⊢ <;> assumption

/-- M ordinary diagonals and 2(M−1) crossed filled-star products. -/
def filledEdges (m : ℕ) : (Fin (m+2) ⊕ Bool × Fin (m+1)) ↪ Fin (m+2) × Fin (m+2) where
  toFun := Sum.elim (fun i => (i,i)) star
  inj' := by
    intro i j h
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (congrArg Prod.fst h)
    · have h₁ : i=(star j).1 := congrArg Prod.fst h
      have h₂ : i=(star j).2 := congrArg Prod.snd h
      exact (star_ne j (h₁.symm.trans h₂)).elim
    · have h₁ : (star i).1=j := congrArg Prod.fst h
      have h₂ : (star i).2=j := congrArg Prod.snd h
      exact (star_ne i (h₁.trans h₂.symm)).elim
    · exact congrArg Sum.inr (star_inj h)

abbrev Trace (m : ℕ) (filled : Bool) :=
  Fin (m+2) ⊕ if filled then Bool × Fin (m+1) else Fin (m+2)

def pattern (m : ℕ) (filled : Bool) :
    Trace m filled ↪ Fin (m+2) × Fin (m+2) := by
  cases filled
  · exact plainEdges m
  · exact filledEdges m

def mixed (M : P → ℕ) (F : P → Bool) :
    (Σ p, Trace (M p) (F p)) ↪ Edges (fun p => M p + 2) where
  toFun i := ⟨i.1,pattern (M i.1) (F i.1) i.2⟩
  inj' := by
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    have he : i=j := congrArg Sigma.fst h
    subst j
    have hv : pattern (M i) (F i) p = pattern (M i) (F i) q := by simpa using h
    rw [(pattern (M i) (F i)).injective hv]

theorem card_trace (m : ℕ) (filled : Bool) [Fintype (Trace m filled)] :
    Fintype.card (Trace m filled) = (m+2) + if filled then 2*(m+1) else m+2 := by
  cases filled <;> simp [Trace]

instance traceFintype (m : ℕ) (filled : Bool) : Fintype (Trace m filled) := by
  cases filled
  · change Fintype (Fin (m+2) ⊕ Fin (m+2))
    infer_instance
  · change Fintype (Fin (m+2) ⊕ Bool × Fin (m+1))
    infer_instance

/-- Every selected coordinate is backed by a distinct ordinary or crossed
product; the rows of arbitrarily many packet sizes can be merged. -/
def mixedEdges [Fintype P] (M : P → ℕ) (F : P → Bool) :
    Fin (∑ p, ((M p + 2) + if F p then 2 * (M p + 1) else M p + 2)) ↪
      Edges (fun p => M p + 2) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma,card_trace])).symm.toEmbedding.trans
    (mixed M F)

#print axioms mixedEdges
end
end RectangularH3.Packet.VariableReceiver
