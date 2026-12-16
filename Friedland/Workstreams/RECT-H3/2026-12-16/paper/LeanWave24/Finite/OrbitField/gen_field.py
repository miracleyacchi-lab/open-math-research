from pathlib import Path
import json,sys
w=json.loads(Path(sys.argv[1]).read_text())
K=w['p']; p,q=w['blocks']; a,b,c=w['local']; s=len(w['slots'])
R=a*b*c; bc=b*c
ss=', '.join(map(str,range(s)))
stat=f'  rw [show (Finset.univ : Finset (Fin {s})) = '+ '{'+ss+'}'+' by decide]\n'
stat=stat.replace('} by decide','} from by decide')
for n in range(s-1):
  rest=', '.join(map(str,range(n+1,s)))
  stat+=f'  rw [Finset.sum_insert (show ({n} : Fin {s}) ∉ ('+'{'+rest+'}'+f' : Finset (Fin {s})) from by decide)]\n'
stat+='  rw [Finset.sum_singleton]\n'
suffix='_'.join(map(str,w['shape']))
module='OrbitField'+suffix
raw='OrbitDirect'+suffix
t=f"""import PrototypeSolve24
import {raw}Rows
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Push

namespace RectangularH3.{module}
open scoped BigOperators
open {raw}
open Prototype24

abbrev K := ZMod {K}
abbrev Idx := Row {a} {b} {c}

def flat (j : Idx) : Nat := (j.1.val*{b}+j.2.1.val)*{c}+j.2.2.val

theorem bound (j : Idx) : flat j < {R} := by
  obtain ⟨i,l,k⟩ := j
  have hi := i.isLt
  have hl := l.isLt
  have hk := k.isLt
  unfold flat
  omega

theorem decode (i : Fin {a}) (l : Fin {b}) (k : Fin {c}) :
    flat (i,l,k) / {bc} = i.val ∧ flat (i,l,k) / {c} % {b}=l.val ∧
      flat (i,l,k) % {c} = k.val := by
  have hi := i.isLt
  have hl := l.isLt
  have hk := k.isLt
  change ((i.val*{b}+l.val)*{c}+k.val) / {bc} = i.val ∧
    ((i.val*{b}+l.val)*{c}+k.val) / {c} % {b} = l.val ∧
    ((i.val*{b}+l.val)*{c}+k.val) % {c} = k.val
  omega

theorem flat_inj : Function.Injective flat := by
  rintro ⟨i,l,k⟩ ⟨i',l',k'⟩ h
  obtain ⟨h1,h2,h3⟩ := decode i l k
  obtain ⟨g1,g2,g3⟩ := decode i' l' k'
  rw [h,g1] at h1
  rw [h,g2] at h2
  rw [h,g3] at h3
  exact Prod.ext (Fin.ext h1.symm) (Prod.ext (Fin.ext h2.symm) (Fin.ext h3.symm))

def U (i : Fin {a}) : Fin {p} := ⟨u0 i.val % {p}, Nat.mod_lt _ (by decide)⟩
def V (i : Fin {a}) : Fin {q} := ⟨v0 i.val % {q}, Nat.mod_lt _ (by decide)⟩
def W (k : Fin {c}) : Fin {p} := ⟨w0 k.val % {p}, Nat.mod_lt _ (by decide)⟩
def Z (l : Fin {b}) : Fin {q} := ⟨z0 l.val % {q}, Nat.mod_lt _ (by decide)⟩
def f (i : Fin {a}) (k : Fin {c}) : Fin {p} := U i + W k
def g (i : Fin {a}) (l : Fin {b}) : Fin {q} := V i + Z l

theorem fval (i : Fin {a}) (k : Fin {c}) :
   (f i k).val = (u0 i.val+w0 k.val)%{p} := by
  exact (Nat.add_mod _ _ _).symm

theorem gval (i : Fin {a}) (l : Fin {b}) :
   (g i l).val = (v0 i.val+z0 l.val)%{q} := by
  exact (Nat.add_mod _ _ _).symm
"""
for name,n,nm in [('A',a,'a'),('B',b,'b'),('C',c,'c')]:
 branches=''.join(f'if t.val={i} then {nm}{i} j.val else ' for i in range(s-1))+f'{nm}{s-1} j.val'
 t+=f'def {name} (t : Fin {s}) (j : Fin {n}) : K := (({branches} : Nat) : K)\n'
t+=f"""
def al (t : Fin {s}) (i : Fin {a}) (j : Idx) : K :=
  (entry (flat j) (t.val*{a}+i.val) : K)
def be (t : Fin {s}) (l : Fin {b}) (d : Fin {p}) (j : Idx) : K :=
  (entry (flat j) ({s*a}+(t.val*{b}+l.val)*{p}+d.val) : K)
def ga (t : Fin {s}) (k : Fin {c}) (d : Fin {q}) (j : Idx) : K :=
  (entry (flat j) ({s*(a+b*p)}+(t.val*{c}+k.val)*{q}+d.val) : K)
"""
eqs=[]
for i in range(1,s):
 for z in 'uvwz':
  nm=f'e_{z}{i}';eqs.append(nm)
  t+=f'private theorem {nm} : {z}{i} = {z}0 := rfl\n'
t+=f"""
theorem identity (i : Fin {a}) (l : Fin {b}) (k : Fin {c}) (j : Idx) :
    (∑ t : Fin {s}, (al t i j*B t l*C t k + A t i*be t l (f i k) j*C t k +
      A t i*B t l*ga t k (g i l) j)) = if (i,l,k)=j then 1 else 0 := by
  classical
  obtain ⟨ha,hb,hc⟩ := decode i l k
  have hw := {raw}.all_good (bound (i,l,k)) (bound j)
  unfold good at hw
  have hn := beq_iff_eq.mp hw
  have he := congrArg (fun z : Nat => (z : K)) hn
  simp only [ZMod.natCast_mod, entries, ha, hb, hc, List.foldl_cons, List.foldl_nil,
    Nat.cast_add, Nat.cast_mul, Nat.cast_zero{''.join(', '+e for e in eqs)}] at he
{stat}  simp only [A, B, C,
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
end RectangularH3.{module}
"""
t=t.replace('import Mathlib.Tactic.Push','import Mathlib.Tactic.LinearCombination\nimport Mathlib.Tactic.NormNum')
Path(module+'.lean').write_text(t)
