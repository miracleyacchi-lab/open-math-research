import U2Word16
import U2BandBlocks
namespace RectangularH3.U2Jan.Sixteen
open Submodule Cert
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 25000
variable {α β : Type} {m : ℕ}

def read (m : ℕ) (z : ℕ) (i : Fin m) := lane z i.val
def advance (C : β → ℕ) (i : Fin m) (j : β) (k : β) :=
  eliminate m (C k) (C j) i.val
def check (C : β → ℕ) : List (Fin m × β) → Bool
  | [] => true
  | (i,j)::s => decide (read m (C j) i ≠ 0) && check (advance C i j) s
def sweep (C : β → ℕ) : List (Fin m × β) → β → ℕ
  | [] => C
  | (i,j)::s => sweep (advance C i j) s

theorem combine (C : β → ℕ) (i : Fin m) (j k : β) :
    read m (advance C i j k) = read m (C k) +
      (read m (C k) i * reciprocal (read m (C j) i)) • read m (C j) := by
  funext t
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,read,advance,lane_eliminate t.isLt]
  rw [mul_comm (lane (C j) t.val)]

theorem char2 (x : E) : -x=x := rfl

theorem next (C : β → ℕ) (i : Fin m) (j : β) (r : E) (nz : read m (C j) i ≠ 0) :
    Pivot.clear ((r • (read m ∘ C)) j) i ∘ (r • (read m ∘ C)) =
      (r*r*read m (C j) i) • (read m ∘ advance C i j) := by
  funext k l
  simp only [Function.comp_apply,Pi.smul_apply,Pivot.clear,LinearMap.coe_mk,
    AddHom.coe_mk,Pi.neg_apply,smul_eq_mul,combine,Pi.add_apply,sub_eq_add_neg,char2]
  have h : read m (C j) i * reciprocal (read m (C j) i) = 1 :=
    (oneStep (read m (C j) i).n).2.2.2.2.resolve_left nz
  linear_combination -(r*r*read m (C k) i*read m (C j) l) * h

theorem checked (C : β → ℕ) (s : List (Fin m × β)) (ok : check C s=true) :
    Pivot.valid (read m ∘ C) s = true := by
  suffices aux : ∀ r : E,r ≠ 0 → Pivot.valid (r • (read m ∘ C)) s=true by
    simpa only [one_smul] using aux 1 one_ne_zero
  induction s generalizing C with
  | nil => exact fun _ _ => rfl
  | cons p s ih =>
    obtain ⟨i,j⟩ := p
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro r rn
    rw [Pivot.valid,Bool.and_eq_true,decide_eq_true_eq,next C i j r ok.1]
    exact ⟨mul_ne_zero rn ok.1, ih _ ok.2 _ (mul_ne_zero (mul_ne_zero rn rn) ok.1)⟩

variable {V : Submodule E (α → E)} {e : Fin m ↪ α} {C : β → ℕ}
theorem carries (s : List (Fin m × β))
    (present : ∀ j, Window.put e (read m (C j)) ∈ V) :
    ∀ j,Window.put e (read m (sweep C s j)) ∈ V := by
  induction s generalizing C with
  | nil => exact present
  | cons p s ih =>
    obtain ⟨i,j⟩ := p
    rw [sweep]
    apply ih
    intro k
    rw [combine,map_add,map_smul]
    exact V.add_mem (present k) (V.smul_mem _ (present j))

theorem block {S T : Set α} (s : List (Fin m × β))
    (present : ∀ j, Window.put e (read m (C j)) ∈ V) (ok : check C s=true)
    (covers : ∀ i, i ∈ S → i ∉ T → i ∈ Set.range e)
    (pivs : ∀ j, e j ∉ T → j ∈ s.map Prod.fst)
    (later : (∀ j, Window.put e (read m (sweep C s j)) ∈ V) → Window.Filled V T) :
    Window.Filled V S :=
  Window.step (C:=read m ∘ C) present (checked C s ok) covers pivs
    (fun _ => later (carries s present))

theorem full (s : List (Fin m × β)) (ok : check C s=true)
    (all : ∀ i, i ∈ s.map Prod.fst) : span E (Set.range (read m ∘ C))=⊤ :=
  Pivot.full (checked C s ok) all

#print axioms block
#print axioms full
end RectangularH3.U2Jan.Sixteen
