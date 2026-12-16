import Lean.Elab.Tactic.Omega

/-! Deterministic allocation of the repeated interpolation nodes.
Reversed third coordinates ensure that regular twin covectors probe
the prescribed final δ positions. -/
namespace RectangularH3.Four.PairedPacking
noncomputable section
variable {l m δ : Nat}

abbrev Batch (m l : Nat) := (Fin (m/l-1) × Fin l) ⊕ (Fin l ⊕ Fin (m%l))
/-- Members of a pair always have the same slope, even before
perturbation toward a generic set of simple regular nodes. -/
def sameSlope (m l : Nat) (x y : Batch m l) :=
  match x, y with
  | .inl (i,_), .inl (j,_) => i=j
  | .inr (.inr _), .inr (.inr _) => True
  | _,_ => False

def reflected (hd : δ<l) (s : Fin δ) : Fin l :=
  ⟨l-1-s.val,by omega⟩

theorem reflected_inj (hd : δ<l) : Function.Injective (reflected hd) := by
  intro s t h
  have he := congrArg Fin.val h
  simp only [reflected] at he
  exact Fin.ext (by omega)

theorem reflected_range (hd : δ<l) (i : Fin l) (hi : l ≤ i.val+δ) : ∃ s, reflected hd s = i := by
  refine ⟨⟨l-1-i.val,by omega⟩,Fin.ext ?_⟩
  simp only [reflected]
  omega

def allocated (f g : Fin δ → Batch m l) : Prop :=
  Function.Injective f ∧ Function.Injective g ∧
  (∀ s t, f s ≠ g t) ∧ (∀ s, sameSlope m l (f s) (g s))

theorem tail_alloc (ht : 2*δ≤m%l) :
    ∃ f g : Fin δ → Batch m l, allocated f g ∧
      ∀ s, ∃ i : Fin (m%l), f s=.inr (.inr i) ∧ i.val+s.val+1=m%l := by
  let f (s : Fin δ) : Fin (m%l) := ⟨m%l-1-s.val,by omega⟩
  let g (s : Fin δ) : Fin (m%l) := ⟨s.val,by omega⟩
  refine ⟨fun s => .inr (.inr (f s)),fun s => .inr (.inr (g s)),⟨?_,?_,?_,fun _ => trivial⟩,?_⟩
  · intro s t h
    have he := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h))
    simp only [f] at he
    exact Fin.ext (by omega)
  · intro s t h
    have he := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h))
    exact Fin.ext he
  · intro s t h
    have he := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h))
    simp only [f,g] at he
    omega
  · intro s
    exact ⟨f s,rfl,by unfold f;dsimp;omega⟩

theorem row_alloc (hd : δ<l) (hq : 2≤m/l) (h2 : m/l=2 → 2*δ≤l) :
    ∃ f g : Fin δ → Batch m l, allocated f g ∧
      ∀ s, ∃ i, f s=.inl (i,reflected hd s) := by
  let layer (s : Fin δ) : Fin (m/l-1) :=
    ⟨if m/l=2 then 0 else s.val%2,by split <;> omega⟩
  let other (s : Fin δ) : Fin l :=
    ⟨if m/l=2 then s.val else l-1-(if s.val%2=0 then s.val+1 else s.val-1),by split <;> omega⟩
  have inj : Function.Injective other := by
    intro s t h
    have he := congrArg Fin.val h
    simp only [other] at he
    apply Fin.ext
    by_cases h : m/l=2
    · simp [h] at he;omega
    · simp only [if_neg h] at he
      by_cases hs : s.val%2=0 <;> by_cases ht : t.val%2=0 <;> simp [hs,ht] at he <;> omega
  have apart (s t : Fin δ) (he : layer s=layer t) (ha : reflected hd s=other t) : False := by
    have hx := congrArg Fin.val he
    have hy := congrArg Fin.val ha
    simp only [layer] at hx
    simp only [reflected,other] at hy
    by_cases h : m/l=2
    · have hh := h2 h
      simp [h] at hy
      omega
    · simp only [if_neg h] at hx hy
      split at hy <;> omega
  refine ⟨fun s => .inl (layer s,reflected hd s),fun s => .inl (layer s,other s),
    ⟨?_,?_,?_,fun _ => rfl⟩,fun s => ⟨layer s,rfl⟩⟩
  · intro s t h
    exact reflected_inj hd (Prod.mk.inj (Sum.inl.inj h)).2
  · intro s t h
    exact inj (Prod.mk.inj (Sum.inl.inj h)).2
  · intro s t h
    exact apart s t (Prod.mk.inj (Sum.inl.inj h)).1 (Prod.mk.inj (Sum.inl.inj h)).2

#print axioms reflected_inj
#print axioms reflected_range
#print axioms tail_alloc
#print axioms row_alloc
end
end RectangularH3.Four.PairedPacking
