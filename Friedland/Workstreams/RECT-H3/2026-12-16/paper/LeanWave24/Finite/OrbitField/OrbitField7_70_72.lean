import PrototypeSolve24
import OrbitDirect7_70_72Rows
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace RectangularH3.OrbitField7_70_72
open scoped BigOperators
open OrbitDirect7_70_72
open Prototype24

abbrev K := ZMod 241
abbrev Idx := Row 7 7 3

def flat (j : Idx) : Nat := (j.1.val*7+j.2.1.val)*3+j.2.2.val

theorem bound (j : Idx) : flat j < 147 := by
  obtain ⟨i,l,k⟩ := j
  have hi := i.isLt
  have hl := l.isLt
  have hk := k.isLt
  unfold flat
  omega

theorem decode (i : Fin 7) (l : Fin 7) (k : Fin 3) :
    flat (i,l,k) / 21 = i.val ∧ flat (i,l,k) / 3 % 7=l.val ∧
      flat (i,l,k) % 3 = k.val := by
  have hi := i.isLt
  have hl := l.isLt
  have hk := k.isLt
  change ((i.val*7+l.val)*3+k.val) / 21 = i.val ∧
    ((i.val*7+l.val)*3+k.val) / 3 % 7 = l.val ∧
    ((i.val*7+l.val)*3+k.val) % 3 = k.val
  omega

theorem flat_inj : Function.Injective flat := by
  rintro ⟨i,l,k⟩ ⟨i',l',k'⟩ h
  obtain ⟨h1,h2,h3⟩ := decode i l k
  obtain ⟨g1,g2,g3⟩ := decode i' l' k'
  rw [h,g1] at h1
  rw [h,g2] at h2
  rw [h,g3] at h3
  exact Prod.ext (Fin.ext h1.symm) (Prod.ext (Fin.ext h2.symm) (Fin.ext h3.symm))

def U (i : Fin 7) : Fin 10 := ⟨u0 i.val % 10, Nat.mod_lt _ (by decide)⟩
def V (i : Fin 7) : Fin 24 := ⟨v0 i.val % 24, Nat.mod_lt _ (by decide)⟩
def W (k : Fin 3) : Fin 10 := ⟨w0 k.val % 10, Nat.mod_lt _ (by decide)⟩
def Z (l : Fin 7) : Fin 24 := ⟨z0 l.val % 24, Nat.mod_lt _ (by decide)⟩
def f (i : Fin 7) (k : Fin 3) : Fin 10 := U i + W k
def g (i : Fin 7) (l : Fin 7) : Fin 24 := V i + Z l

theorem fval (i : Fin 7) (k : Fin 3) :
   (f i k).val = (u0 i.val+w0 k.val)%10 := by
  exact (Nat.add_mod _ _ _).symm

theorem gval (i : Fin 7) (l : Fin 7) :
   (g i l).val = (v0 i.val+z0 l.val)%24 := by
  exact (Nat.add_mod _ _ _).symm
def A (_t : Fin 1) (j : Fin 7) : K := ((a0 j.val : Nat) : K)
def B (_t : Fin 1) (j : Fin 7) : K := ((b0 j.val : Nat) : K)
def C (_t : Fin 1) (j : Fin 3) : K := ((c0 j.val : Nat) : K)

def al (t : Fin 1) (i : Fin 7) (j : Idx) : K :=
  (entry (flat j) (t.val*7+i.val) : K)
def be (t : Fin 1) (l : Fin 7) (d : Fin 10) (j : Idx) : K :=
  (entry (flat j) (7+(t.val*7+l.val)*10+d.val) : K)
def ga (t : Fin 1) (k : Fin 3) (d : Fin 24) (j : Idx) : K :=
  (entry (flat j) (77+(t.val*3+k.val)*24+d.val) : K)

theorem identity (i : Fin 7) (l : Fin 7) (k : Fin 3) (j : Idx) :
    (∑ t : Fin 1, (al t i j*B t l*C t k + A t i*be t l (f i k) j*C t k +
      A t i*B t l*ga t k (g i l) j)) = if (i,l,k)=j then 1 else 0 := by
  classical
  obtain ⟨ha,hb,hc⟩ := decode i l k
  have hw := OrbitDirect7_70_72.all_good (bound (i,l,k)) (bound j)
  unfold good at hw
  have hn := beq_iff_eq.mp hw
  have he := congrArg (fun z : Nat => (z : K)) hn
  simp only [ZMod.natCast_mod, entries, ha, hb, hc, List.foldl_cons, List.foldl_nil,
    Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at he
  rw [show (Finset.univ : Finset (Fin 1)) = {0} from by decide]
  rw [Finset.sum_singleton]
  simp only [A, B, C,
    al, be, ga, fval, gval]
  by_cases hh : (i,l,k)=j
  · rw [if_pos hh]
    have hz := congrArg flat hh
    rw [if_pos hz] at he
    norm_num at he ⊢
    linear_combination he
  · rw [if_neg hh]
    have hz : flat (i,l,k) ≠ flat j := fun H => hh (flat_inj H)
    rw [if_neg hz] at he
    norm_num at he ⊢
    linear_combination he

theorem proto : Prototype24.Local A B C f g :=
  Prototype24.solve_of_columns A B C f g al be ga identity

#print axioms identity
#print axioms proto
end RectangularH3.OrbitField7_70_72
