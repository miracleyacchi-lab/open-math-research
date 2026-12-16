import PrototypeSolve24
import OrbitDirect9_85_88Rows
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace RectangularH3.OrbitField9_85_88
open scoped BigOperators
open OrbitDirect9_85_88
open Prototype24

abbrev K := ZMod 1123
abbrev Idx := Row 9 5 8

def flat (j : Idx) : Nat := (j.1.val*5+j.2.1.val)*8+j.2.2.val

theorem bound (j : Idx) : flat j < 360 := by
  obtain ⟨i,l,k⟩ := j
  have hi := i.isLt
  have hl := l.isLt
  have hk := k.isLt
  unfold flat
  omega

theorem decode (i : Fin 9) (l : Fin 5) (k : Fin 8) :
    flat (i,l,k) / 40 = i.val ∧ flat (i,l,k) / 8 % 5=l.val ∧
      flat (i,l,k) % 8 = k.val := by
  have hi := i.isLt
  have hl := l.isLt
  have hk := k.isLt
  change ((i.val*5+l.val)*8+k.val) / 40 = i.val ∧
    ((i.val*5+l.val)*8+k.val) / 8 % 5 = l.val ∧
    ((i.val*5+l.val)*8+k.val) % 8 = k.val
  omega

theorem flat_inj : Function.Injective flat := by
  rintro ⟨i,l,k⟩ ⟨i',l',k'⟩ h
  obtain ⟨h1,h2,h3⟩ := decode i l k
  obtain ⟨g1,g2,g3⟩ := decode i' l' k'
  rw [h,g1] at h1
  rw [h,g2] at h2
  rw [h,g3] at h3
  exact Prod.ext (Fin.ext h1.symm) (Prod.ext (Fin.ext h2.symm) (Fin.ext h3.symm))

def U (i : Fin 9) : Fin 17 := ⟨u0 i.val % 17, Nat.mod_lt _ (by decide)⟩
def V (i : Fin 9) : Fin 11 := ⟨v0 i.val % 11, Nat.mod_lt _ (by decide)⟩
def W (k : Fin 8) : Fin 17 := ⟨w0 k.val % 17, Nat.mod_lt _ (by decide)⟩
def Z (l : Fin 5) : Fin 11 := ⟨z0 l.val % 11, Nat.mod_lt _ (by decide)⟩
def f (i : Fin 9) (k : Fin 8) : Fin 17 := U i + W k
def g (i : Fin 9) (l : Fin 5) : Fin 11 := V i + Z l

theorem fval (i : Fin 9) (k : Fin 8) :
   (f i k).val = (u0 i.val+w0 k.val)%17 := by
  exact (Nat.add_mod _ _ _).symm

theorem gval (i : Fin 9) (l : Fin 5) :
   (g i l).val = (v0 i.val+z0 l.val)%11 := by
  exact (Nat.add_mod _ _ _).symm
def A (t : Fin 2) (j : Fin 9) : K := ((if t.val=0 then a0 j.val else a1 j.val : Nat) : K)
def B (t : Fin 2) (j : Fin 5) : K := ((if t.val=0 then b0 j.val else b1 j.val : Nat) : K)
def C (t : Fin 2) (j : Fin 8) : K := ((if t.val=0 then c0 j.val else c1 j.val : Nat) : K)

def al (t : Fin 2) (i : Fin 9) (j : Idx) : K :=
  (entry (flat j) (t.val*9+i.val) : K)
def be (t : Fin 2) (l : Fin 5) (d : Fin 17) (j : Idx) : K :=
  (entry (flat j) (18+(t.val*5+l.val)*17+d.val) : K)
def ga (t : Fin 2) (k : Fin 8) (d : Fin 11) (j : Idx) : K :=
  (entry (flat j) (188+(t.val*8+k.val)*11+d.val) : K)
private theorem e_u1 : u1 = u0 := rfl
private theorem e_v1 : v1 = v0 := rfl
private theorem e_w1 : w1 = w0 := rfl
private theorem e_z1 : z1 = z0 := rfl

theorem identity (i : Fin 9) (l : Fin 5) (k : Fin 8) (j : Idx) :
    (∑ t : Fin 2, (al t i j*B t l*C t k + A t i*be t l (f i k) j*C t k +
      A t i*B t l*ga t k (g i l) j)) = if (i,l,k)=j then 1 else 0 := by
  classical
  obtain ⟨ha,hb,hc⟩ := decode i l k
  have hw := OrbitDirect9_85_88.all_good (bound (i,l,k)) (bound j)
  unfold good at hw
  have hn := beq_iff_eq.mp hw
  have he := congrArg (fun z : Nat => (z : K)) hn
  simp only [ZMod.natCast_mod, entries, ha, hb, hc, List.foldl_cons, List.foldl_nil,
    Nat.cast_add, Nat.cast_mul, Nat.cast_zero, e_u1, e_v1, e_w1, e_z1] at he
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} from by decide]
  rw [Finset.sum_insert (show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) from by decide)]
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
end RectangularH3.OrbitField9_85_88
