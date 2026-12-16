import ModTwoGroups29
import BoseCells25

namespace RectangularH3.ShortPencil.Steiner.Directed.ModTwo
noncomputable section

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {s : ℕ}

theorem diff (c : Fin 3) : ax c ≠ byy c := by fin_cases c <;> decide

def kept (p : Fin 5 ↪ Fin (3*s+2)) (c : Fin 3) :=
  ({p (ax c),p (byy c)} : Finset (Fin (3*s+2)))ᶜ

def index (p : Fin 5 ↪ Fin (3*s+2)) (c : Fin 3) :
    Fin (3*s) ≃ ↥(kept p c) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe,kept,Finset.card_compl,Fintype.card_fin,
      Finset.card_pair (p.injective.ne (diff c))]
    omega)

def run (p : Fin 5 ↪ Fin (3*s+2)) (c : Fin 3) (q : Fin s) (i : Fin 3) :=
  (index p c (Bose.pos q i)).val

theorem run_cover (p : Fin 5 ↪ Fin (3*s+2)) (c : Fin 3) {i : Fin (3*s+2)}
    (ha : i ≠ p (ax c)) (hb : i ≠ p (byy c)) :
    ∃ q k, i=run p c q k := by
  have hi : i ∈ kept p c := by simp [kept,ha,hb]
  obtain ⟨j,hj⟩ := (index p c).surjective ⟨i,hi⟩
  obtain ⟨q,k,rfl⟩ := Bose.pos_cover j
  exact ⟨q,k,congrArg Subtype.val hj.symm⟩

/-- Every physical limb starts by spending two labels on each
triple of owners outside its chosen pair, and one on that pair.
All but one quotient scalar are now filled. The two moments needed
for the unpaid cell have both been constructed. -/
theorem limb (S : Submodule ℂ (I × J × Fin 3 → ℂ))
    (p : Fin 5 ↪ Fin (3*s+2)) (c : Fin 3)
    (α : Fin (3*s+2) → I) (β : Fin (3*s+2) → J)
    (own : ∀ i, cell (α i) (β i) (moment i) ∈ S)
    (prod : ∀ q b w, cell (α (run p c q (lo b))) (β (run p c q (lo b))) w +
      cell (α (run p c q (hi b))) (β (run p c q (hi b))) w ∈ S)
    (pair : ∀ w, cell (α (p (ax c))) (β (p (ax c))) w +
      cell (α (p (byy c))) (β (p (byy c))) w ∈ S) :
    (∀ i, i ≠ p (ax c) → i ≠ p (byy c) → ∀ w, cell (α i) (β i) w ∈ S) ∧
    (cell (α (p (ax c))) (β (p (ax c))) (moment (p (byy c))) ∈ S) ∧
    (cell (α (p (byy c))) (β (p (byy c))) (moment (p (ax c))) ∈ S) := by
  refine ⟨?_,(S.add_mem_iff_left (own _)).mp (pair _),(S.add_mem_iff_right (own _)).mp (pair _)⟩
  intro i ha hb w
  obtain ⟨q,k,rfl⟩ := run_cover p c ha hb
  have h : Function.Injective (run p c q) := fun _ _ he =>
    Bose.pos_inj q ((index p c).injective (Subtype.ext he))
  exact chain_all S (α ∘ run p c q) (β ∘ run p c q) (run p c q) h
    (fun _ => own _) (prod q) k w

theorem x_other (c : Fin 3) :
    (if c=2 then (4:Fin 5) else 0) ≠ ax c ∧ (if c=2 then (4:Fin 5) else 0) ≠ byy c := by
  fin_cases c <;> decide

theorem y_other (c : Fin 3) :
    (if c=1 then (1:Fin 5) else 2) ≠ ax c ∧ (if c=1 then (1:Fin 5) else 2) ≠ byy c := by
  fin_cases c <;> decide

#print axioms run_cover
#print axioms limb
end
end RectangularH3.ShortPencil.Steiner.Directed.ModTwo
