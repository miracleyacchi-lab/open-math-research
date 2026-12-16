import PacketMultiGlue
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Cyclic allocation of every full axis, not just immediate predecessors

The partial source of g is g+d+1. Its full targets are g+1 through
g+d. Their labels are exactly the full incoming sources of g, in reverse
order. The coefficient map and the velocity are global functions.
-/
namespace RectangularH3.Packet.Multi

noncomputable section
variable {a d m r : ℕ} (ha : d+2≤a) (ρ : Fin a × Fin m ≃ Fin r)

def hop (j : Fin d) : Fin a := ⟨j.val+1,by omega⟩
def step : Fin a := ⟨d+1,by omega⟩

def groups (g : Fin a) : Family m d r where
  src i := ρ (g+step ha,i)
  full j i := ρ (g+hop ha j,i)
  part i := ρ (g,i)

def dirs (g : Fin a) (j : Fin d) := axis (g+hop ha j)

theorem groups_inj (g : Fin a) : Function.Injective (groups ha ρ g).all := by
  let _ : NeZero a := ⟨by omega⟩
  have hs : g ≠ g+step ha := by
    intro h
    have hu : 0 = step ha := add_left_cancel ((add_zero g).trans h)
    have := congrArg Fin.val hu
    simp [step] at this
  have hh (j : Fin d) : g ≠ g+hop ha j := by
    intro h
    have hu : 0 = hop ha j := add_left_cancel ((add_zero g).trans h)
    have := congrArg Fin.val hu
    simp [hop] at this
  have hj (j : Fin d) : g+hop ha j ≠ g+step ha := by
    intro h
    have he := congrArg Fin.val (add_left_cancel h)
    simp only [hop,step] at he
    omega
  have h₁ : Function.Injective (groups ha ρ g).part :=
    fun _ _ he => (Prod.mk.inj (ρ.injective he)).2
  have h₂ : Function.Injective (fun p : Fin d × Fin m => (groups ha ρ g).full p.1 p.2) := by
    rintro ⟨j,l⟩ ⟨j',l'⟩ he
    change ρ (g+hop ha j,l) = ρ (g+hop ha j',l') at he
    obtain ⟨he,hl⟩ := Prod.mk.inj (ρ.injective he)
    have h₃ := congrArg Fin.val (add_left_cancel he)
    simp only [hop] at h₃
    exact Prod.ext (Fin.ext (by dsimp; omega)) hl
  have h₃ : Function.Injective (groups ha ρ g).src :=
    fun _ _ he => (Prod.mk.inj (ρ.injective he)).2
  refine Function.Injective.sumElim ?_ h₃ ?_
  · apply h₁.sumElim h₂
    intro i p he
    exact hh p.1 (Prod.mk.inj (ρ.injective he)).1
  intro p q he
  cases p with
  | inl i => exact hs (Prod.mk.inj (ρ.injective he)).1
  | inr p => exact hj p.1 (Prod.mk.inj (ρ.injective he)).1

theorem covers : Covers (groups ha ρ) (dirs ha) := by
  let _ : NeZero a := ⟨by omega⟩
  intro g j
  have he : hop ha j.rev + hop ha j = step ha := by
    apply Fin.ext
    have ht : (hop ha j.rev).val + (hop ha j).val < a := by
      simp only [hop,Fin.val_rev]
      omega
    rw [Fin.val_add_eq_of_add_lt ht]
    simp only [hop,step,Fin.val_rev]
    omega
  refine ⟨g-hop ha j.rev,j.rev,?_,?_⟩
  · funext i
    simp only [groups,← he,← add_assoc,sub_add_cancel]
  simp only [dirs,sub_add_cancel]

theorem common (t : Fin m → ℂ) (u : ℕ) :
    ∃ (x f : ListOf r a) (s : Fin r → ℂ) (V : ListOf r a), ∀ g,
      Source (groups ha ρ g) t u x f s V (dirs ha g) (axis g) := by
  let _ : NeZero a := ⟨by omega⟩
  let owner (l : Fin r) := (ρ.symm l).1
  let target (l : Fin r) := owner l - step ha
  let x : ListOf r a := fun l => axis (owner l)
  let f : ListOf r a := fun l => ∑ j, dirs ha (target l) j
  let s : Fin r → ℂ := fun l => t (ρ.symm l).2
  let V : ListOf r a := fun l => s l ^ u • axis (target l)
  refine ⟨x,f,s,V,fun g => ?_⟩
  constructor <;> intros <;>
    simp only [groups,dirs,x,f,s,V,owner,target,Equiv.symm_apply_apply,add_sub_cancel_right]

end
#print axioms groups_inj
#print axioms covers
#print axioms common
end RectangularH3.Packet.Multi
