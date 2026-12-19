"""Generate row/root proofs using only strict and independent kernel passes."""
import argparse
from pathlib import Path
from collections import defaultdict
import re
p=argparse.ArgumentParser()
p.add_argument('src',type=Path); p.add_argument('logs',type=Path)
p.add_argument('--dst',type=Path)
args=p.parse_args()
dst=args.dst or args.src
rows=defaultdict(list)
def success(m):
    return all((x:=args.logs/(m+e)).is_file() and 'exit=0' in x.read_text() for e in ('.strict','.kernel'))
def add(a,b,n,m,t,kind):
    if not success(m):return
    rows[a].append((b,n,m,'MassBlock.of'+kind+' '+t))
singleton=[(25,77,'CenteredPairedAdjacentWidth','width25_77_ok')]
for k,(a,b) in enumerate([(25,76),(25,99),(31,55),(36,102),(42,139),(47,187)]):
    singleton.append((a,b,f'CenteredPairedWidthBatch{k:02}',f'ok_{a}_{b}'))
for a,b,m,t in singleton:add(a,b,1,m,t,'OldWidth')
for f in args.logs.glob('CenteredProduction*.kernel'):
    m=f.stem
    source=args.src/(m+'.lean')
    if not source.exists():continue
    h=re.search(r'theorem (range_\w+).*checkWidthRange (\d+) (\d+) (\d+)',source.read_text())
    if h:
        t,a,b,n=h.groups()
        add(int(a),int(b),int(n),m,t,'Old')
for f in args.logs.glob('CenteredGroupA*.kernel'):
    m=f.stem
    h=re.fullmatch(r'CenteredGroupA(\d+)B(\d+)N(\d+)',m)
    if h:
        a,b,n=map(int,h.groups())
        add(a,b,n,m,f'group_{a}_{b}_{n}_ok','New')
done=[]
for a in range(25,48):
    entries=sorted(rows[a])
    union={j for b,n,*_ in entries for j in range(b,b+n)}
    if not set(range(a,4*a))<=union:continue
    name=f'CenteredAllWidthsA{a:02}'
    imports='\n'.join('import '+m for m in sorted(set(x[2] for x in entries)))
    items=',\n  '.join(x[3] for x in entries)
    src=f'''import CenteredWidthCover
{imports}

namespace RectangularH3.Centered.ResidueGridAudit
def closedRow{a} : List (MassBlock {a}) := [
  {items}]
theorem closedRow{a}_check : massRowCovered {a} closedRow{a}=true := by decide +kernel
theorem closedWidthMass{a} (b : Nat) (hl : {a}≤b) (hh : b<4*{a}) : WidthMass {a} b :=
  widthMass_of_coveredRow {a} b closedRow{a} closedRow{a}_check hl hh
#print axioms closedWidthMass{a}
end RectangularH3.Centered.ResidueGridAudit
'''
    target=dst/(name+'.lean')
    if not target.exists():target.write_text(src)
    done.append(a)
    print(name)
if done==list(range(25,48)):
    imports='\n'.join(f'import CenteredAllWidthsA{a:02}' for a in done)
    cases='\n'.join(f'  if h : a={a} then h.symm ▸ closedRow{a} else' for a in done)
    exacts='\n'.join(f'  · simpa [allCheckedRows] using closedRow{a}_check' for a in done)
    ors=' ∨ '.join(f'a={a}' for a in done)
    rfls='|'.join('rfl' for _ in done)
    src=f'''{imports}
namespace RectangularH3.Centered.ResidueGridAudit
def allCheckedRows (a : ℕ) : List (MassBlock a) :=
{cases}
  []
theorem allCheckedRows_cover (a : ℕ) (h₀ : 25≤a) (h₁ : a≤47) :
    massRowCovered a (allCheckedRows a)=true := by
  have h : {ors} := by omega
  rcases h with {rfls}
{exacts}
theorem paired_all_mass_final (a b c : ℕ) (hd : pairedShape a b c=true)
    (s : Int) (hs : 0≤s ∧ s<(envelopeFor a b c).a)
    (hgs : (envelopeFor a b c).g∣s) :
    let e := envelopeFor a b c
    ∃ rc, indexedReceipt receiptBins (e.phaseKey s)=some rc ∧
      keyOf rc=e.phaseKey s ∧ rc.packet.mass (e.phase s) :=
  paired_mass_of_coveredRows allCheckedRows allCheckedRows_cover a b c hd s hs hgs
#print axioms paired_all_mass_final
end RectangularH3.Centered.ResidueGridAudit
'''
    t=dst/'CenteredAllPairedMass.lean'
    if not t.exists():t.write_text(src)
    print(t.stem)
