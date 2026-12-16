import MatchingSliceMatrix
import MatchingSliceRows
import Mathlib.Logic.Equiv.Fin.Rotate

namespace RectangularH3.Boundary.Matching
open RectangularH3.Packet

noncomputable section
variable {a b c r t : ℕ}

theorem next_ne (hc : 2≤c) (g : Fin c) : finRotate c g≠g := by
  cases c with
  | zero => omega
  | succ n =>
    have H := coe_finRotate g
    intro h
    rw [h] at H
    split at H
    · rename_i HH
      have hv : g.val=n := congrArg Fin.val HH
      omega
    · omega

def block (q : (Fin c × Fin t) ↪ Fin r) (hc : 2≤c) (g : Fin c) : Fin t ⊕ Fin t ↪ Fin r :=
  ⟨fun s => q (s.elim (fun i => (g,i)) (fun i => (finRotate c g,i))),by
     intro i j he
     have H := q.injective he
     cases i <;> cases j
     · exact congrArg Sum.inl (Prod.mk.inj H).2
     · exact (next_ne hc g (Prod.mk.inj H).1.symm).elim
     · exact (next_ne hc g (Prod.mk.inj H).1).elim
     · exact congrArg Sum.inr (Prod.mk.inj H).2⟩

def zbase (q : (Fin c × Fin t) ↪ Fin r) : ListOf r c :=
  Function.extend q (fun p => axis p.1) (fun _ => 0)

def motion (q : (Fin c × Fin t) ↪ Fin r) : ListOf r c :=
  Function.extend q (fun p => (p.2.val:ℂ) • axis ((finRotate c).symm p.1)) (fun _ => 0)

theorem owner_z (q : (Fin c × Fin t) ↪ Fin r) (hc : 2≤c) (g : Fin c) (i : Fin t) :
    zbase q (owners (block q hc g) i) = axis g :=
  q.injective.extend_apply _ _ (g,i)

theorem donor_z (q : (Fin c × Fin t) ↪ Fin r) (hc : 2≤c) (g : Fin c) (i : Fin t) :
    zbase q (block q hc g (.inr i)) = axis (finRotate c g) :=
  q.injective.extend_apply _ _ (finRotate c g,i)

theorem donor_motion (q : (Fin c × Fin t) ↪ Fin r) (hc : 2≤c) (g : Fin c) (i : Fin t) :
    motion q (block q hc g (.inr i)) = (i.val:ℂ) • axis g := by
  change motion q (q (finRotate c g,i))=_
  unfold motion
  rw [q.injective.extend_apply,Equiv.symm_apply_apply]

theorem donor_cross (q : (Fin c × Fin t) ↪ Fin r) (hc : 2≤c) (g : Fin c)
    (x : ListOf r a) (y : ListOf r b) (i j : Fin t) :
    box (x (block q hc g (.inr i))) (y (block q hc g (.inr j))) (axis g) ∈
      thirdLimit x y (zbase q) (motion q) := by
  by_cases h : i=j
  · subst j
    exact ordinary x y _ _ _ _
  have H : (i.val:ℂ) ≠ (j.val:ℂ) := by
    intro h'
    apply h
    exact Fin.ext (by exact_mod_cast h')
  apply crossed _ _ _ _ _ _ _ _ (sub_ne_zero.mpr H)
  · rw [donor_z,donor_z]
  · rw [donor_motion,donor_motion,sub_smul]

#print axioms donor_cross
end
end RectangularH3.Boundary.Matching
