#!/usr/bin/env python3
"""Lower the 28 exact mixed seats to determinant statements on the
same catalog raw witness and proof skeletons with finite geometry."""
import argparse,json,sys
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('repo',type=Path)
p.add_argument('out',type=Path)
p.add_argument('witnesses',type=Path)
p.add_argument('--coverage-dir',type=Path,default=Path('/tmp/h3-w189-coverage'))
x=p.parse_args()
sys.path.insert(0,str(x.coverage_dir))
from paired_roster_catalog155 import read_pin,receipts
pin,cases,ns=read_pin(x.repo)
rows=json.loads(x.witnesses.read_text())
def li(xs):return '['+','.join(map(str,xs))+']'
modules={}
for q in rows:
    a,b,c,r=q['format'];g=q['receiver'];j=q['seat'];seed=q['seed']
    assert b*r<2**20 and seed==1
    fmt=f'A{a}B{b}C{c}';d=x.out/fmt
    mod=f'PairedConcrete{fmt}R{g}S{j}'
    modules[(a,b,c,r,g,j)]=mod
    cat=receipts(pin,a,b,c-(a+b-2),ns)
    m=cat['owner_counts'];start=[sum(m[:o]) for o in range(a)]
    s=cat['receivers'][g]['slots'][j]
    pair=[t for t in s['tickets'] if t['combination'] is not None]
    assert len(pair)==2
    donors=[t['owner'] for t in pair]
    ks=[t['combination']['dimension'] for t in pair]
    hs=[t['eval']-start[o]-cat['data'][o][0] for t,o in zip(pair,donors)]
    tags=q['columns']
    pure=[l for l,e in tags if l is not None]
    natural=[]
    pidx=0; kidx=[0,0]
    for l,e in tags:
        if l is not None:
            natural.append(pidx)
            pidx+=1
        else:
            h=next(i for i,t in enumerate(pair) if t['eval']==e)
            natural.append(len(pure)+(ks[0] if h==1 else 0)+kidx[h])
            kidx[h]+=1
    k=b-m[g];N=c-m[g]-m[(g-1)%a]
    assert len(tags)==k and sorted(natural)==list(range(k)) and pidx==len(pure) and kidx==ks
    inv=[natural.index(i) for i in range(k)]
    m_pure=len(pure)
    nat_labels=[f'.inl {n}' if n<m_pure else f'.inr (.inl {n-m_pure})' if n<m_pure+ks[0]
                else f'.inr (.inr {n-m_pure-ks[0]})' for n in natural]
    n=len(pure);k1,k2=ks;h1,h2=hs;i1,i2=donors
    frame=f'frameR{g}';prefix=f'PairedInput{fmt}'
    title=f'RectangularH3.SmallWide.Paired186.Input{fmt}.R{g}.Overlap{j}'
    expected=[t['eval'] for t in pair]
    for i,t in enumerate(pair):
        assert cat['data'][t['owner']][0]+hs[i]<m[t['owner']]
    s=f"""import PairedConcreteOverlap194
import PairedParkMiller194
import PairedExceptionalClose{fmt}R{g}

namespace {title}
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.RepChart153
noncomputable section

def pure (i : Fin {n}) : Fin {r} :=
  (#{li(pure)} : Array (Fin {r}))[i.val]!
abbrev order : Fin {k} ≃ Fin {n} ⊕ (Fin {k1} ⊕ Fin {k2}) where
  toFun i := (#{li(nat_labels)} : Array (Fin {n} ⊕ (Fin {k1} ⊕ Fin {k2})))[i.val]!
  invFun i := match i with
    | .inl j => (#{li(inv[:n])} : Array (Fin {k}))[j.val]!
    | .inr (.inl j) => (#{li(inv[n:n+k1])} : Array (Fin {k}))[j.val]!
    | .inr (.inr j) => (#{li(inv[n+k1:])} : Array (Fin {k}))[j.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def tail₁ : Fin (tailWidth {i1}) := ⟨{h1},by decide +kernel⟩
def tail₂ : Fin (tailWidth {i2}) := ⟨{h2},by decide +kernel⟩
abbrev chart₁ : TicketChart {r} {b} {k1} :=
  catalogTicketChart194 roster next {i1} tail₁ {k1} (massFits _) (tailFit _) (by decide +kernel)
abbrev chart₂ : TicketChart {r} {b} {k2} :=
  catalogTicketChart194 roster next {i2} tail₂ {k2} (massFits _) (tailFit _) (by decide +kernel)

abbrev point := catalogIntegerRaw194 {r} {b} {seed}
abbrev Rank : Prop :=
  let y := point.map (Int.castRingHom (ZMod 65521))
  (twoTicketSeat y (lab roster {g}) ({frame} {g}).symm pure
    (chart₁.eval y) (chart₂.eval y) order).det ≠ 0

theorem evalFirst (col : Fin {k}) (i : Fin {k1}) (hh : order col = .inr (.inl i)) :
    mark ({j} : Fin {N}) col = lab roster {i1} (tailTicketEvaluation (tailFit {i1}) tail₁) := by
  have read : ∀ col i, order col = .inr (.inl i) → (thirdLabels ({j} : Fin {N}))[col.val]! = {expected[0]} :=
    by decide +kernel
  apply Fin.ext
  rw [mark_readback, read col i hh, label_readback]
  decide +kernel

theorem evalSecond (col : Fin {k}) (i : Fin {k2}) (hh : order col = .inr (.inr i)) :
    mark ({j} : Fin {N}) col = lab roster {i2} (tailTicketEvaluation (tailFit {i2}) tail₂) := by
  have read : ∀ col i, order col = .inr (.inr i) → (thirdLabels ({j} : Fin {N}))[col.val]! = {expected[1]} :=
    by decide +kernel
  apply Fin.ext
  rw [mark_readback, read col i hh, label_readback]
  decide +kernel

theorem tagPure (col : Fin {k}) (i : Fin {n}) (hh : order col = .inl i) :
    rawTag ({j} : Fin {N}) col = some (pure i) := by
  have read : ∀ col i, order col = .inl i → (rawLabels ({j} : Fin {N}))[col.val]! = some (pure i).val :=
    by decide +kernel
  apply Option.map_injective (fun _ _ he => Fin.ext he)
  exact (rawBands.tag_value {g} rawLabels thirdLabels (by decide) rawChecks thirdLength
    ({j} : Fin {N}) col).trans (read col i hh)

set_option maxRecDepth 2048 in
def physical_of_rank (hr : Rank) :
    PhysicalMiddleSeat (c:={c}) roster next
      (withSplitAddress roster coreWidth tailWidth ink) {frame}
      ({g} : Fin {a}) (mark {j}) := by
  refine concreteOverlap194 (g:=({g} : Fin {a})) (k₁:={k1}) (k₂:={k2}) roster next ink {frame} {i1} {i2} tail₁ tail₂
    (massFits _) (massFits _) (tailFit _) (tailFit _) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) pure order (mark {j})
    evalFirst evalSecond ?_ point hr
  intro x z hx col i he
  exact raw_origin {frame} x z hx {j} col (tagPure col i he)

#print axioms physical_of_rank
end
end {title}
"""
    (d/(mod+'.lean')).write_text(s)
for a,b,c,r in sorted({key[:4] for key in modules}):
    file=x.out/f'A{a}B{b}C{c}'
    ms=[(g,j,mod) for (A,B,C,R,g,j),mod in sorted(modules.items()) if (a,b,c,r)==(A,B,C,R)]
    ns0=f'RectangularH3.SmallWide.Paired186.InputA{a}B{b}C{c}'
    lines=[f'import PairedOverlapGridA{a}B{b}C{c}',*[f'import {mod}' for _,_,mod in ms]]
    lines+=['',f'namespace {ns0}',
            'open RectangularH3.EarlyTransport46','',
            'structure ExactOverlapRanks : Prop where']
    for g,j,mod in ms:
        lines.append(f'  r{g}s{j} : R{g}.Overlap{j}.Rank')
    lines+=['','noncomputable def seats_of_rank (p : ExactOverlapRanks) : ExactOverlapSeats where']
    for g in sorted({g for g,_,_ in ms}):
        lines.append(f'  r{g} := {{')
        for G,j,_ in ms:
            if G==g: lines.append(f'    seat{j} := R{g}.Overlap{j}.physical_of_rank p.r{g}s{j}')
        lines.append('  }')
    lines+=['',f'theorem grid_of_overlap_ranks (p : ExactOverlapRanks) : GridSpan {a} {b} {c} (expected {a} {b} {c}) :=',
            '  grid_of_overlap (seats_of_rank p)','','#print axioms grid_of_overlap_ranks',f'end {ns0}','']
    (file/f'PairedOverlapRankGridA{a}B{b}C{c}.lean').write_text('\n'.join(lines))
assert len(modules)==28
print(f'Generated {len(modules)} concrete overlaps and five rank-only grid handoffs')
