import json,sys,hashlib
from pathlib import Path
b=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(b).hexdigest()=="ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f"
r=json.loads(b)["receivers"][0]
p=Path(sys.argv[2])
with p.open("w") as f:
 def put(t): print(t,file=f)
 put("""import SplitUnitSeat162
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split162.Pilot
open Matrix Submodule RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split159
noncomputable section""")
 slots=[]
 for i,s in enumerate(r["slots"]):
  if any(t['combination'] is not None for t in s['tickets']): continue
  a=s["completion"]+sum(([v["eval"]]+v["pure"] for v in s["tickets"]),[])
  assert len(a)==27 and len(set(a))==27 and min(a)>=39 and max(a)<593
  slots.append(i)
  put(f'def unit{i} : List ℕ := [{",".join(map(str,a))}]')
  put(f'theorem good{i} : unit{i}.Nodup ∧ unit{i}.length = 27 ∧ unit{i}.all (fun n => 39≤n && n<593) = true := by decide +kernel')
 put("def slots : Fin 30 → Fin 39 := !["+','.join(map(str,slots))+"]")
 put("def unitLabels : Fin 30 → List ℕ")
 for n,i in enumerate(slots): put(f"  | {n} => unit{i}")
 put("  | _ => []")
 put("""theorem unitLabels_good (s : Fin 30) :
  (unitLabels s).Nodup ∧ (unitLabels s).length=27 ∧
    (unitLabels s).all (fun n => 39≤n && n<593)=true := by
  fin_cases s""")
 for i in slots: put(f"  · exact good{i}")
 put("""
theorem unit_bound (s : Fin 30) (n : ℕ) (hn : n ∈ unitLabels s) : 39≤n ∧ n<593 := by
  have hh := List.all_eq_true.mp (unitLabels_good s).2.2 n hn
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using hh

def unitMarks (s : Fin 30) : Fin 27 ↪ Fin 593 where
  toFun j := ⟨(unitLabels s)[j.val]'(by rw [(unitLabels_good s).2.1]; exact j.isLt),
    (unit_bound s _ (List.getElem_mem _)).2⟩
  inj' := by
    intro i j h
    apply Fin.ext
    exact (List.getElem_inj (unitLabels_good s).1).mp (congrArg Fin.val h)

theorem unit30_local (s : Fin 30) (E : Fin 39 ⊕ Fin 27 ≃ Fin 66) :
    ∃ p : RawVar 593 66 → ℂ,
      span ℂ (Set.range (fun j : Fin 27 => vecMul (fun i => p (unitMarks s j,i))
        ((polyHead E (markRows (Fin.castLEEmb (by decide) : Fin 39 ↪ Fin 593))).map (MvPolynomial.eval p))))=⊤ := by
  apply unit_seat_local (b:=66) (s:=39)
  intro i j e
  have h := (unit_bound s _ (List.getElem_mem (l:=unitLabels s)
    (n:=j.val) (by rw [(unitLabels_good s).2.1]; exact j.isLt))).1
  have he := congrArg Fin.val e
  change i.val=(unitLabels s)[j.val]'(by rw [(unitLabels_good s).2.1]; exact j.isLt) at he
  omega

#print axioms unit30_local
end
end RectangularH3.SmallWide.Split162.Pilot""")
