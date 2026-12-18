#!/usr/bin/env python3
import collections,hashlib,json,sys
from pathlib import Path
d=Path(sys.argv[1] if len(sys.argv)>1 else '/tmp/h3-paired-general186/middle/PairedOrdinary186.json').read_bytes()
assert hashlib.sha256(d).hexdigest()=='28eff2d8a381e4a993a6ba113bfe2dd3d12e1d1cfbed30defff0d09971ad54fd'
d=json.loads(d); assert (d['a'],d['b'],d['c'],d['rank']) == (16,71,131,689)
inkmask=[2190433349632,8787503108096,8504035274752,6579889922048,
         8744553439232,4088808890368,3264175161344,6528350306304,
         4329327034368,8658654068736,4123168604160,1649267441664,
         0,4191888097280,8778913193984,7679401586688]

def recognizes(g,m,e):
    if m==e: return True
    o=min(15,e//43); base=43*o
    W=27 if o==14 else 28; T=16 if o>=14 else 15
    mass=lambda i: 44 if i==15 else 43
    cap=mass(o)-(71-mass((o+1)%16))
    colored=lambda i: (o+2+((inkmask[o]>>i)&1 if 0<=i<W+T else 0))%16==g
    return (base<=m<base+W and base<=e<base+W and m!=e and
            m-base-(0 if m<e else 1)<cap and colored(min(m,e)-base)) or (
            base+W<=m<e<base+W+T and colored(m-base))

for g in ([int(sys.argv[2])] if len(sys.argv)>2 else range(1,16)):
    w = 27 if g==15 else 28
    n = 44 if g==15 else 45
    rows=[]; unit=[]; count=collections.Counter()
    for s,c in enumerate(d['receivers'][g]['slots']):
        R=[(x,x) for x in c['completion']]
        for t in c['tickets']:
            ev=t['eval']; R += [(ev,ev)] + [(x,ev) for x in t['pure']]
            if t['combination'] is not None:
                R.extend((None,ev) for _ in range(t['combination']['dimension']))
        assert len(R)==w
        assert all(0<=e<689 and (m is None or 0<=m<689 and recognizes(g,m,e)) for m,e in R)
        if all(m is not None for m,e in R): unit.append(s)
        count['combination'] += sum(m is None for m,e in R)
        count['ordinary_or_pure'] += sum(m is not None for m,e in R)
        rows.append(R)
    assert len(rows)==n
    src='''import PairedPhysical188
import PairedOrdinaryThird@G@187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Paired187.Ordinary
noncomputable section

def rawReceipt@G@ (s : Fin @N@) : List (Option ℕ) := match s.val with
'''
    src+=''.join(f'  | {s} => ['+','.join('none' if m is None else f'some {m}' for m,e in R)+']\n' for s,R in enumerate(rows))
    src+='''  | _ => []

def unitSlots@G@ (s : Fin @U@) : Fin @N@ :=
  (#[@SLOTS@] : Array (Fin @N@))[s.val]!

theorem thirdLength@G@ (s : Fin @N@) : (labels@G@ s).length=@W@ := (checks@G@ s).1

set_option maxHeartbeats 1600000 in
theorem rawCheck@G@ (s : Fin @N@) : (rawReceipt@G@ s).length=@W@ ∧
    ((rawReceipt@G@ s).zip (labels@G@ s)).all (checkRaw188 @G@)=true := by
  fin_cases s <;> decide +kernel

abbrev rawMiddle@G@ := rawMiddle188 @G@ rawReceipt@G@ labels@G@ rawCheck@G@

theorem raw_origin@G@ (y : ListOf 689 71) (z : ListOf 689 131)
    (H : ∀ i, Matrix (Fin 71) (Fin (71-mass i)) ℂ)
    (hH : ∀ i, QuotientSplit (labels y (lab roster i)) (H i))
    (hP : ∀ i (j : Fin (71-mass (next i)) ↪ Fin (mass i)),
      (((labels y (lab roster i))*H (next i)).submatrix j id).det≠0)
    (s : Fin @N@) (j : Fin @W@) {m : Fin 689} (hm : rawMiddle@G@ s j=some m) :
    box (axis (@G@:Fin 16)) (y m) (z (mark@G@ s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) y z :=
  raw_origin188 @G@ rawReceipt@G@ labels@G@ mark@G@ rawCheck@G@
    thirdLength@G@ mark@G@_readback y z H hH hP s j hm

#print axioms rawCheck@G@
#print axioms raw_origin@G@
end
end RectangularH3.SmallWide.Paired186.Ordinary
'''
    for key,val in [('G',g),('N',n),('W',w),('U',len(unit)),('SLOTS',','.join(map(str,unit)))]: src=src.replace('@'+key+'@',str(val))
    Path(f'PairedPhysical{g}188.lean').write_text(src)
    print(f'{g} {dict(count)} {len(unit)} unit-only seats')
