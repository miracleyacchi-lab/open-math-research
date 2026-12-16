import PrototypeSolve24
import OrbitDirect9_63_65Rows
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace RectangularH3.OrbitField9_63_65
open scoped BigOperators
open OrbitDirect9_63_65
open Prototype24

abbrev K := ZMod 547
abbrev Idx := Row 9 9 5

def flat (j : Idx) : Nat := (j.1.val*9+j.2.1.val)*5+j.2.2.val

theorem bound (j : Idx) : flat j < 405 := by
  obtain ⟨i,l,k⟩ := j
  have hi := i.isLt
  have hl := l.isLt
  have hk := k.isLt
  unfold flat
  omega

theorem decode (i : Fin 9) (l : Fin 9) (k : Fin 5) :
    flat (i,l,k) / 45 = i.val ∧ flat (i,l,k) / 5 % 9=l.val ∧
      flat (i,l,k) % 5 = k.val := by
  have hi := i.isLt
  have hl := l.isLt
  have hk := k.isLt
  change ((i.val*9+l.val)*5+k.val) / 45 = i.val ∧
    ((i.val*9+l.val)*5+k.val) / 5 % 9 = l.val ∧
    ((i.val*9+l.val)*5+k.val) % 5 = k.val
  omega

theorem flat_inj : Function.Injective flat := by
  rintro ⟨i,l,k⟩ ⟨i',l',k'⟩ h
  obtain ⟨h1,h2,h3⟩ := decode i l k
  obtain ⟨g1,g2,g3⟩ := decode i' l' k'
  rw [h,g1] at h1
  rw [h,g2] at h2
  rw [h,g3] at h3
  exact Prod.ext (Fin.ext h1.symm) (Prod.ext (Fin.ext h2.symm) (Fin.ext h3.symm))

def U (i : Fin 9) : Fin 7 := ⟨u0 i.val % 7, Nat.mod_lt _ (by decide)⟩
def V (i : Fin 9) : Fin 13 := ⟨v0 i.val % 13, Nat.mod_lt _ (by decide)⟩
def W (k : Fin 5) : Fin 7 := ⟨w0 k.val % 7, Nat.mod_lt _ (by decide)⟩
def Z (l : Fin 9) : Fin 13 := ⟨z0 l.val % 13, Nat.mod_lt _ (by decide)⟩
def f (i : Fin 9) (k : Fin 5) : Fin 7 := U i + W k
def g (i : Fin 9) (l : Fin 9) : Fin 13 := V i + Z l

theorem fval (i : Fin 9) (k : Fin 5) :
   (f i k).val = (u0 i.val+w0 k.val)%7 := by
  exact (Nat.add_mod _ _ _).symm

theorem gval (i : Fin 9) (l : Fin 9) :
   (g i l).val = (v0 i.val+z0 l.val)%13 := by
  exact (Nat.add_mod _ _ _).symm
def A (t : Fin 3) (j : Fin 9) : K := ((if t.val=0 then a0 j.val else if t.val=1 then a1 j.val else a2 j.val : Nat) : K)
def B (t : Fin 3) (j : Fin 9) : K := ((if t.val=0 then b0 j.val else if t.val=1 then b1 j.val else b2 j.val : Nat) : K)
def C (t : Fin 3) (j : Fin 5) : K := ((if t.val=0 then c0 j.val else if t.val=1 then c1 j.val else c2 j.val : Nat) : K)

def al (t : Fin 3) (i : Fin 9) (j : Idx) : K :=
  (entry (flat j) (t.val*9+i.val) : K)
def be (t : Fin 3) (l : Fin 9) (d : Fin 7) (j : Idx) : K :=
  (entry (flat j) (27+(t.val*9+l.val)*7+d.val) : K)
def ga (t : Fin 3) (k : Fin 5) (d : Fin 13) (j : Idx) : K :=
  (entry (flat j) (216+(t.val*5+k.val)*13+d.val) : K)
private theorem e_u1 : u1 = u0 := rfl
private theorem e_v1 : v1 = v0 := rfl
private theorem e_w1 : w1 = w0 := rfl
private theorem e_z1 : z1 = z0 := rfl
private theorem e_u2 : u2 = u0 := rfl
private theorem e_v2 : v2 = v0 := rfl
private theorem e_w2 : w2 = w0 := rfl
private theorem e_z2 : z2 = z0 := rfl

theorem identity (i : Fin 9) (l : Fin 9) (k : Fin 5) (j : Idx) :
    (∑ t : Fin 3, (al t i j*B t l*C t k + A t i*be t l (f i k) j*C t k +
      A t i*B t l*ga t k (g i l) j)) = if (i,l,k)=j then 1 else 0 := by
  classical
  obtain ⟨ha,hb,hc⟩ := decode i l k
  have hw := OrbitDirect9_63_65.all_good (bound (i,l,k)) (bound j)
  unfold good at hw
  have hn := beq_iff_eq.mp hw
  have he := congrArg (fun z : Nat => (z : K)) hn
  simp only [ZMod.natCast_mod, entries, ha, hb, hc, List.foldl_cons, List.foldl_nil,
    Nat.cast_add, Nat.cast_mul, Nat.cast_zero, e_u1, e_v1, e_w1, e_z1, e_u2, e_v2, e_w2, e_z2] at he
  rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} from by decide]
  rw [Finset.sum_insert (show (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) from by decide)]
  rw [Finset.sum_insert (show (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) from by decide)]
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
end RectangularH3.OrbitField9_63_65
