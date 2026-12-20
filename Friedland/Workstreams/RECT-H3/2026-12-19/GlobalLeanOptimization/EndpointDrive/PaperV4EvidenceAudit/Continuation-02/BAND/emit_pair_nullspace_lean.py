#!/usr/bin/env python3
import hashlib,json,sys
from pathlib import Path
source,d=map(Path,sys.argv[1:3])
raw=source.read_bytes()
assert hashlib.sha256(raw).hexdigest()=="61a51877c3c5044b113afab1ef8a128b47b6307c4690d810121f040d34015a32"
e=json.loads(raw)["events"][0]
assert (e["stage"],e["label"],e["m"],e["n"])==("pairs",0,135,169)
assert len(e["pivot"])==135 and len(e["free"])==34
def array(v): return "#["+",".join(map(str,v))+"]"
def flat(m): return sum(m,[])
d.mkdir(parents=True,exist_ok=True)
p=e["pivot"]+e["free"]; pi=[p.index(i) for i in range(169)]
words=flat(e["N"])
blocks=[words[i:i+272] for i in range(0,len(words),272)]
parts="\n".join(f"private def pairPilotNPart{i} : Array Nat := {array(v)}" for i,v in enumerate(blocks))
cases="\n".join(f"  | {i} => pairPilotNPart{i}.getD (n%272) 0" for i in range(len(blocks)))
ns="RectangularH3.LowDeficit.BAND"
(d/"BandPairPilotKernelTables.lean").write_text(f"""import BandExactNullspaceRows
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases

namespace {ns}
open scoped BigOperators Matrix
open Matrix

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

{parts}
def pairPilotNWord (n : Nat) : Nat :=
  match n / 272 with
{cases}
  | _ => 0
def pairPilotFreeData : Array Nat := {array(e['free'])}

def pairPilotN : Matrix (Fin 13 × Fin 13) (Fin 34) (ZMod 1009) :=
  fun p j => (pairPilotNWord ((13*p.1.val+p.2.val)*34+j.val) : Nat)

def pairPilotIndex (i : Fin 169) : Fin 13 × Fin 13 :=
  (⟨i.val / 13, (Nat.div_lt_iff_lt_mul (by decide)).mpr i.isLt⟩, ⟨i.val % 13, Nat.mod_lt _ (by decide)⟩)

/-- Index bound of the literal numerical free list. -/
theorem pairPilotFree_lt : ∀ i : Fin 34, pairPilotFreeData.getD i.val 0 < 169 := by decide +kernel
def pairPilotFree (i : Fin 34) : Fin 13 × Fin 13 :=
  pairPilotIndex ⟨pairPilotFreeData.getD i.val 0,pairPilotFree_lt i⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem pairPilotN_free :
    pairPilotN.submatrix pairPilotFree id = (1 : Matrix (Fin 34) (Fin 34) (ZMod 1009)) := by
  have h : ∀ i j : Fin 34,
      pairPilotNWord (((pairPilotFreeData.getD i.val 0)/13*13+
        (pairPilotFreeData.getD i.val 0)%13)*34+j.val) = (if i=j then 1 else 0) := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  have hh := congrArg (fun n : Nat => (n : ZMod 1009)) (h i j)
  simpa [pairPilotN, pairPilotFree, pairPilotIndex, Matrix.one_apply, Nat.mul_comm _ 13] using hh

#print axioms pairPilotN_free
end {ns}
""")
for r in (0,):
    (d/f"BandPairKernelActualRow{r}.lean").write_text(f"""import BandPairPilotKernelTables
import BandPairPilotRow{r}

namespace {ns}
open scoped BigOperators Matrix
open Matrix

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 40000000 in
theorem pairPilot_annihilation_row{r} :
    ∀ j : Fin 34, (pairMatrix pilot1395.coordX pilot1395.coordY * pairPilotN) {r} j = 0 := by
  have hnum : ∀ f : Fin 34, (∑ i : Fin 13, ∑ j : Fin 13,
      pairPilotRow{r}.getD (13*i.val+j.val) 0 *
        pairPilotNWord ((13*i.val+j.val)*34+f.val)) % 1009 = 0 := by
    intro i
    fin_cases i <;> decide +kernel
  intro f
  have hp (i j : Fin 13) := literal_pair_pilot_row{r} i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hp, pairPilotN, ← Nat.cast_mul, ← Nat.cast_sum]
  rw [← ZMod.natCast_mod, hnum]
  rfl

#print axioms pairPilot_annihilation_row{r}
end {ns}
""")
