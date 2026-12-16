import GaleBlocks
import GaleRestrict
import Mathlib.Data.Fintype.Sigma

/-! A pair of donor rows owns m-1 private coordinates each and one shared
center; a remaining single row owns m-1 coordinates. All labels and
supports are encoded directly, including underfilled blocks. -/
namespace RectangularH3.Gale
open Nodal
noncomputable section

abbrev Group (k s : ℕ) := Fin k ⊕ Fin s

abbrev Donors {k s : ℕ} : Group k s → Type
  | .inl _ => Fin 2
  | .inr _ => Fin 1

abbrev Slots (m : ℕ) {k s : ℕ} : Group k s → Type
  | .inl _ => Option (Fin 2 × Fin (m-1))
  | .inr _ => Fin (m-1)

instance {k s : ℕ} (g : Group k s) : Fintype (Donors g) := by
  cases g
  · exact Fin.fintype 2
  · exact Fin.fintype 1
instance {k s : ℕ} (g : Group k s) : DecidableEq (Donors g) := by
  cases g
  · exact inferInstanceAs (DecidableEq (Fin 2))
  · exact inferInstanceAs (DecidableEq (Fin 1))
instance {k s m : ℕ} (g : Group k s) : Fintype (Slots m g) := by
  cases g
  · exact inferInstanceAs (Fintype (Option (Fin 2 × Fin (m-1))))
  · exact Fin.fintype (m-1)

def slotWeight {k s m : ℕ} (g : Group k s) (j : Donors g) (u : Slots m g) : ℂ :=
  match g with
  | .inl _ => u.elim 1 (fun p => if p.1 = j then 1 else 0)
  | .inr _ => 1

abbrev Complete (m : ℕ) {k s : ℕ} (g : Group k s) := Donors g ⊕ Slots m g

def completeCharge {k s m : ℕ} (g : Group k s) (j : Donors g) (p : Complete m g) : ℂ :=
  p.elim (fun l => if l = j then 1 else 0) (slotWeight g j)

abbrev Paired (m : ℕ) := Fin 2 ⊕ Option (Fin 2 × Fin (m-1))
abbrev Single (m : ℕ) := Fin 1 ⊕ Fin (m-1)

def pairCharge (m : ℕ) (j : Fin 2) (p : Paired m) : ℂ :=
  p.elim (fun l => if l = j then 1 else 0) (fun u => u.elim 1 (fun p => if p.1 = j then 1 else 0))

def singleCharge (m : ℕ) (j : Fin 1) (p : Single m) : ℂ :=
  p.elim (fun l => if l = j then 1 else 0) (fun _ => 1)

variable {k s m c r : ℕ}

theorem card_donors : Fintype.card (Σ g : Group k s, Donors g) = 2*k+s := by
  rw [Fintype.card_sigma,Fintype.sum_sum_type]
  have h₁ (i : Fin k) : Fintype.card (Donors (.inl i : Group k s)) = 2 := Fintype.card_fin _
  have h₂ (i : Fin s) : Fintype.card (Donors (.inr i : Group k s)) = 1 := Fintype.card_fin _
  simp only [h₁,h₂,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  simp only [Nat.cast_id,Nat.mul_comm k 2]

theorem card_slots : Fintype.card (Σ g : Group k s, Slots m g) =
    k*(2*(m-1)+1)+s*(m-1) := by
  rw [Fintype.card_sigma,Fintype.sum_sum_type]
  have h₁ (i : Fin k) : Fintype.card (Slots m (.inl i : Group k s)) = 2*(m-1)+1 := by
    change Fintype.card (Option (Fin 2 × Fin (m-1))) = _
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have h₂ (i : Fin s) : Fintype.card (Slots m (.inr i : Group k s)) = m-1 := Fintype.card_fin _
  simp only [h₁,h₂,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

variable (P : Fin c ↪ (Σ g : Group k s, Slots m g))

abbrev Owner (g : Group k s) := { j : Fin c // (P j).1 = g }
abbrev Partial (g : Group k s) := Donors g ⊕ Owner P g

def ownerSlot (g : Group k s) (u : Owner P g) : Slots m g := cast (congrArg (Slots m) u.property) (P u.val).2

private theorem cast_transport {I : Type*} (F : I → Type*) {i j : I}
    (h : i = j) (x : F i) : cast (congrArg F h) x = h ▸ x := by
  cases h
  rfl

theorem ownerSlot_injective (g : Group k s) : Function.Injective (ownerSlot P g) := by
  intro u v h
  apply Subtype.ext
  apply P.injective
  refine Sigma.ext (u.property.trans v.property.symm) ?_
  exact (cast_heq (congrArg (Slots m) u.property) (P u.val).2).symm.trans
    ((heq_of_eq h).trans (cast_heq (congrArg (Slots m) v.property) (P v.val).2))

def toFull (g : Group k s) : Partial P g ↪ Complete m g where
  toFun p := p.elim Sum.inl (fun p => Sum.inr (ownerSlot P g p))
  inj' := by
    rintro (i|i) (j|j) h <;> simp_all only [Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,
      reduceCtorEq,Sum.inr.injEq]
    exact ownerSlot_injective P g h

variable (e : Fin c ⊕ (Σ g : Group k s, Donors g) ≃ Fin r)

def toLabels (g : Group k s) : Partial P g ↪ Fin r where
  toFun p := e (p.elim (fun j => .inr ⟨g,j⟩) (fun u => .inl u.val))
  inj' := by
    intro u v h
    have he := e.injective h
    cases u <;> cases v <;> simp_all only [Sum.elim_inl,Sum.elim_inr,
      Sum.inr.injEq,reduceCtorEq,Sum.inl.injEq,Subtype.val_inj,Sigma.mk.inj_iff,heq_eq_eq,true_and]

def groupWeights (l : Σ g : Group k s, Donors g) (u : Fin c) : ℂ :=
  if h : (P u).1 = l.1 then slotWeight l.1 l.2 (h ▸ (P u).2) else 0

theorem label_coeff (g : Group k s) (j : Donors g) (u : Partial P g) :
    ownerRelation e (groupWeights P) ⟨g,j⟩ (toLabels P e g u) =
      completeCharge (m := m) g j (toFull P g u) := by
  rcases u with i|u
  · change ownerRelation e _ ⟨g,j⟩ (e (.inr ⟨g,i⟩)) =
      completeCharge g j (.inl i)
    simp [ownerRelation,completeCharge]
  · change ownerRelation e _ ⟨g,j⟩ (e (.inl u.val)) =
      completeCharge g j (.inr (ownerSlot P g u))
    simp [ownerRelation,groupWeights,completeCharge,ownerSlot,u.property,cast_transport]

theorem label_off (g : Group k s) (j : Donors g) (p : Fin r)
    (hp : p ∉ Set.range (toLabels P e g)) :
    ownerRelation e (groupWeights P) ⟨g,j⟩ p = 0 := by
  obtain ⟨p,rfl⟩ := e.surjective p
  rcases p with k|⟨g',i⟩
  · have h : (P k).1 ≠ g := fun he => hp ⟨.inr ⟨k,he⟩,rfl⟩
    simp [ownerRelation,groupWeights,h]
  · have h : g' ≠ g := by
      intro he
      subst g'
      exact hp ⟨.inl i,rfl⟩
    have h' : (⟨g',i⟩ : Σ g : Group k s, Donors g) ≠ ⟨g,j⟩ :=
      fun eq => h (congrArg Sigma.fst eq)
    simp [ownerRelation,h']

theorem label_cover (p : Fin r) : ∃ g, p ∈ Set.range (toLabels P e g) := by
  obtain ⟨p,rfl⟩ := e.surjective p
  rcases p with p|⟨g,j⟩
  · exact ⟨(P p).1,.inr ⟨p,rfl⟩,rfl⟩
  · exact ⟨g,.inl j,rfl⟩

end
end RectangularH3.Gale
