#!/usr/bin/env python3
"""Render one audited ordinary paired receipt as independently checkable Lean input.
Run emit_catalog.py first. No Python-side rank computation.
"""
import argparse, hashlib, json, re
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('receipt',type=Path)
p.add_argument('--receiver',action='append',type=int,help='Can be repeated; default all supplied receivers')
p.add_argument('--out',type=Path,default=Path('.'))
opt=p.parse_args()
payload=opt.receipt.read_bytes()
d=json.loads(payload)
a,b,c,r=[d[k] for k in ('a','b','c','rank')]
m=d['owner_counts']; starts=d['start']; offset=d['offset']
w,t,mask=map(list,zip(*d['data']))
owner=[i for i,v in enumerate(m) for _ in range(v)]
assert a>1 and b>0 and r>0 and len(m)==a and starts==[sum(m[:i]) for i in range(a)] and sum(m)==r
prefix=f'PairedInputA{a}B{b}C{c}'
ns=f'RectangularH3.SmallWide.Paired186.InputA{a}B{b}C{c}'
args={'A':a,'B':b,'C':c,'R':r,'PREFIX':prefix,'NS':ns, 'OFFSET': offset}
def farray(arr): return '#['+','.join(map(str,arr))+']'
def flist(arr): return '['+','.join(map(str,arr))+']'
def write(name,source,**vals):
    source=re.sub(r'@@([A-Z0-9]+)@@',lambda m:str((args|vals)[m[1]]),source)
    (opt.out/(name+'.lean')).write_text(source)
opt.out.mkdir(parents=True,exist_ok=True)
write(prefix,'''import PairedIntervalThird187
import PairedUnitRecognition186
import SplitRoster158
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-! Arithmetic input only. Original receipt pin: @@PIN@@.
Input JSON SHA256: @@SHA@@. -/
namespace @@NS@@
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open scoped BigOperators
noncomputable section

def mass (g : Fin @@A@@) : ℕ := (@@MASSES@@ : Array ℕ)[g.val]!
def start (g : Fin @@A@@) : ℕ := (@@STARTS@@ : Array ℕ)[g.val]!
def coreWidth (g : Fin @@A@@) : ℕ := (@@WIDTHS@@ : Array ℕ)[g.val]!
def tailWidth (g : Fin @@A@@) : ℕ := (@@TAILS@@ : Array ℕ)[g.val]!
def inkMask (g : Fin @@A@@) : ℕ := (@@MASKS@@ : Array ℕ)[g.val]!
def paint (g : Fin @@A@@) (j : ℕ) : ℕ :=
  (g.val+@@OFFSET@@+(if (inkMask g).testBit j then 1 else 0))%@@A@@
def ink (g : Fin @@A@@) (j : Fin (mass g)) : Fin @@A@@ :=
  ⟨paint g j.val,Nat.mod_lt _ (by decide)⟩
theorem ink_readback (g : Fin @@A@@) (j : Fin (mass g)) : (ink g j).val=paint g j.val := rfl

theorem endpoint : ∀ (g : Fin @@A@@), start g+mass g≤@@R@@ := by decide +kernel
theorem disjoint : ∀ (g h : Fin @@A@@), g<h → start g+mass g≤start h := by decide +kernel
theorem totalMass : (∑ g,mass g)=@@R@@ := by decide +kernel
def roster : (Σ g,Fin (mass g)) ≃ Fin @@R@@ := intervalRoster mass start endpoint disjoint totalMass
theorem label_readback (i : Fin @@A@@) (j : Fin (mass i)) :
    (lab roster i j).val=start i+j.val := rfl
theorem orderedRoster (i : Fin @@A@@) :
    StrictMono (fun j : Fin (mass i) => (roster ⟨i,j⟩).val) := by
  intro u v h
  change start i+u.val<start i+v.val
  exact Nat.add_lt_add_left h _

def next : Equiv.Perm (Fin @@A@@) := finRotate @@A@@
theorem noFixed : ∀ g, next g≠g := by decide +kernel
theorem massFits : ∀ g, mass g≤@@B@@ := by decide +kernel
theorem massOverlap : ∀ g i, @@B@@-mass i≤mass g := by decide +kernel

def cap (i : Fin @@A@@) : ℕ := mass i-(@@B@@-mass (next i))
theorem capFull : ∀ i, (@@B@@-mass (next i))+cap i=mass i := by decide +kernel
theorem coreCap : ∀ i, cap i≤coreWidth i-1 := by decide +kernel
theorem coreSize : ∀ i, (coreWidth i-1)+1=coreWidth i := by decide +kernel
theorem coreFit : ∀ i, 0+((coreWidth i-1)+1)≤mass i := by decide +kernel
theorem tailFit : ∀ i, coreWidth i+tailWidth i≤mass i := by decide +kernel
theorem tailCap : ∀ i, cap i≤coreWidth i := by decide +kernel
def leading : Fin @@A@@ → CoreBand @@B@@ mass next coreWidth tailWidth :=
  fun i => ⟨i,0,coreWidth i-1,cap i,capFull i,coreCap i,coreFit i,
    Or.inl ⟨rfl,coreSize i⟩⟩
def tail : Fin @@A@@ → TailBand @@B@@ mass next coreWidth tailWidth :=
  fun i => ⟨i,cap i,capFull i,tailFit i,tailCap i⟩
theorem tailBound : ∀ i, tailWidth (tail i).owner≤(tail i).d := by decide +kernel

#print axioms label_readback
#print axioms tailBound
end
end @@NS@@
''', PIN=d['commit'],SHA=hashlib.sha256(payload).hexdigest(), MASSES=farray(m),STARTS=farray(starts),WIDTHS=farray(w),TAILS=farray(t),MASKS=farray(mask))
# The candidate owner is a lookup, not a claimed equivalence inverse.
# The generic recognition theorem checks both labels against the owner block.
# Use packed runs for cheap checked lookup.
def packed(values,base):
    assert base>0 and all(0<=x<base for x in values)
    chunks=[sum(x*base**i for i,x in enumerate(values[j:j+16])) for j in range(0,len(values),16)]
    assert [chunks[j//16]//base**(j%16)%base for j in range(len(values))]==values
    return farray(chunks)
terminal=[i for i in range(a) if m[i]-w[i]-t[i] > m[i]+m[(i+1)%a]-b]
terminal_lines='\n'.join(f'  | {i} => some (⟨{i}, {w[i]+t[i]}, {m[i]-w[i]-t[i]-1}, {m[i]+m[(i+1)%a]-b}, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)' for i in terminal)
write(prefix+'Bands','''import @@PREFIX@@
import PairedCatalogRaw189

namespace @@NS@@
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section
def candidate (e : ℕ) : Fin @@A@@ :=
  ⟨(@@OWNER@@ : Array ℕ)[e/16]! / @@A@@^(e%16) % @@A@@,Nat.mod_lt _ (by decide)⟩
def terminal (i : Fin @@A@@) : Option (CoreBand @@B@@ mass next coreWidth tailWidth) :=
  match i.val with
@@TERMINAL@@  | _ => none

def rawBands : CatalogRawBands @@B@@ mass next coreWidth tailWidth :=
  ⟨start,paint,candidate,leading,terminal,tail,tailBound⟩
end
end @@NS@@
''', OWNER=packed(owner,a),TERMINAL=terminal_lines+'\n' if terminal_lines else '')
for rec in d['receivers']:
    g=rec['receiver']
    if opt.receiver is not None and g not in opt.receiver: continue
    cols=rec['columns']; width=rec['width']; slots=len(cols); q=m[g]+m[(g-1)%a]
    assert width==b-m[g] and slots==c-q
    assignment=[0]*r; seen={}
    for i,row in enumerate(cols):
        assert len(row)==width
        for x in row:
            e=x['e']; assert 0<=e<r and owner[e] not in {g,(g-1)%a}
            assert seen.setdefault(e,i)==i
            assignment[e]=i
    def match_rows(fn): return '\n'.join(f'  | {i} => {flist(fn(row))}' for i,row in enumerate(cols))
    raw=match_rows(lambda row:['none' if x['m'] is None else f"some {x['m']}" for x in row])
    third=match_rows(lambda row:[x['e'] for x in row])
    packbase=2**(slots-1).bit_length()
    args2={'G':g,'Q':q,'N':slots,'K':width,'SLOT':packed(assignment,packbase),'BASE':packbase,'RAW':raw,'THIRD':third}
    write(prefix+f'R{g}','''import @@PREFIX@@

namespace @@NS@@.R@@G@@
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin @@N@@) : List (Option ℕ) :=
  match i.val with
@@RAW@@
  | _ => []

def thirdLabels (i : Fin @@N@@) : List ℕ :=
  match i.val with
@@THIRD@@
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (@@SLOT@@ : Array ℕ)[x/16]! / @@BASE@@^(x%16) % @@BASE@@
def thirdData : ThirdReceipt @@C@@ mass next (@@G@@ : Fin @@A@@) :=
  ⟨thirdLabels,rawSlot⟩
set_option maxHeartbeats 5000000 in
theorem thirdChecks (i : Fin @@N@@) : thirdData.check start @@R@@ @@K@@ i := by
  fin_cases i <;> unfold ThirdReceipt.check <;> decide +kernel
def mark (i : Fin @@N@@) (j : Fin @@K@@) : Fin @@R@@ := thirdData.mark thirdChecks i j
theorem mark_readback (i : Fin @@N@@) (j : Fin @@K@@) :
    (mark i j).val=(thirdLabels i)[j.val]! := thirdData.mark_readback thirdChecks i j
theorem thirdLength (i : Fin @@N@@) : (thirdLabels i).length=@@K@@ := (thirdChecks i).1

theorem third (T : Fin @@Q@@ ⊕ Fin @@N@@ ≃ Fin @@C@@) :
    ∃ q : RawVar @@R@@ @@C@@ → ℂ,
      (pivotBlock T ((markRows (b:=@@C@@) (thirdHead roster next noFixed @@G@@)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed @@G@@))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end @@NS@@.R@@G@@
''',**args2)
    write(prefix+f'RawR{g}','''import @@PREFIX@@R@@G@@
import @@PREFIX@@Bands

namespace @@NS@@.R@@G@@
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin @@N@@) : (rawLabels s).length=@@K@@ ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (@@G@@ : Fin @@A@@) @@R@@)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin @@N@@) (j : Fin @@K@@) : Option (Fin @@R@@) :=
  rawBands.tag (@@G@@ : Fin @@A@@) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames @@B@@ mass)
    (x : RawVar @@R@@ @@B@@ → ℂ) (z : ListOf @@R@@ @@C@@) (hx : ChartsAt roster next F x)
    (s : Fin @@N@@) (j : Fin @@K@@) {m : Fin @@R@@} (hm : rawTag s j=some m) :
    box (axis (@@G@@ : Fin @@A@@)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (@@G@@ : Fin @@A@@) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end @@NS@@.R@@G@@
''',**args2)
