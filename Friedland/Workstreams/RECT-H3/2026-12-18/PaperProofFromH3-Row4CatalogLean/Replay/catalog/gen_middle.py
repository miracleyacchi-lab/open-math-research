#!/usr/bin/env python3
"""Emit middle/masked proof instantiation from an arithmetic catalog receipt.

Use the checked receiver-0 Lean source as the template. Only the header and
short generic instantiation tail are specialized; all ordered lists are
regenerated verbatim from the chosen finite receipt. This is a source emitter,
not a trusted validator. Each emitted Lean module must be checked separately.
"""
import argparse,json,re
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("receipt",type=Path)
p.add_argument("template",type=Path)
p.add_argument("--receiver",type=int,default=0)
args=p.parse_args()
z=json.loads(args.receipt.read_text())
g=args.receiver
r=next(d for d in z["receivers"] if d["receiver"]==g)
a,b,c,rank=[z[k] for k in ("a","b","c","rank")]
n,u,s,k,t=[len(r["bank_specs"]),len(r["unit_slots"]),len(r["columns"]),r["width"],z["owner_counts"][g]]
assert n+u==s and s>0 and k==b-t
src=args.template.read_text()
intro,_,rest=src.partition("def unitSeat")
assert rest and "abbrev frameR0" in rest
tail="abbrev frameR0"+rest.split("abbrev frameR0",1)[1]
f0=(a,b,c)==(17,76,147) and g==0
bn="Pilot1776147R0Bank" if f0 else f"PilotA{a}B{b}C{c}R{g}Bank"
intro=intro.replace("Pilot1776147R0Bank",bn)
def specialize(txt):
 # Replace semantic index occurrences before replacing dimension words.
 for w in ("mass","start","roster","label_readback"):
  txt=re.sub(rf"\b{w} 0\b",w+" INDEXMARK",txt)
 txt=txt.replace("(0 : Fin 17)","(INDEXMARK : Fin 17)")
 txt=txt.replace("≠ 0 :=","≠ INDEXMARK :=").replace(" = 0 := by\n  fin_cases i"," = INDEXMARK := by\n  fin_cases i")
 nums={17:a,76:b,147:c,798:rank,54:s,33:u,21:n,30:k,46:t}
 txt=re.sub(r"\b(17|76|147|798|54|33|21|30|46)\b",lambda m:str(nums[int(m[0])]),txt)
 txt=txt.replace("INDEXMARK",str(g))
 txt=txt.replace("InputA17B76C147",f"InputA{a}B{b}C{c}").replace("Pilot17_76_147",f"Pilot{a}_{b}_{c}")
 txt=txt.replace("R0",f"R{g}")
 return txt
def li(xs): return '['+','.join(map(str,xs))+']'
data=f"""def unitSeat (i : Fin {u}) : Fin {s} := (#{li(r['unit_slots'])} : Array (Fin {s}))[i.val]!
def bankSeat (i : Fin {n}) : Fin {s} := (#{li(r['bank_slots'])} : Array (Fin {s}))[i.val]!
def maskedTailNat (i : Fin {n}) : ℕ := (#{li([x['tailIndex'] for x in r['bank_specs']])} : Array ℕ)[i.val]!
def middleDecode (s : Fin {s}) : Fin {u} ⊕ Fin {n} :=
  (#{li(r['decode'])} : Array (Fin {u} ⊕ Fin {n}))[s.val]!

theorem seat_readback (s : Fin {s}) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin {u}) : List ℕ :=
  match i.val with
"""+''.join(f"  | {j} => {li(v)}\n" for j,v in enumerate(r["unit_labels"]))+"  | _ => []\n\n\n"
print(specialize(intro)+data+specialize(tail),end="")
