#!/usr/bin/env python3
"""Produce exact chart bindings as separate Lean modules.

Finite comparisons here are kernel-evaluated. They intentionally compare
the actual catalog expressions with the certificate blocks; failure of
elaboration or resource exhaustion is not a positive numerical verdict.
"""
import argparse,json
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('witnesses',type=Path,help='output of exceptional_rank_charts.py')
p.add_argument('out',type=Path)
x=p.parse_args()
allw=json.loads(x.witnesses.read_text())
assert len(allw)==28
for q in allw:
    a,b,c,r=q['format'];g=q['receiver'];s=q['seat']
    F=f'A{a}B{b}C{c}'; O=f'{F}R{g}S{s}'
    folder=x.out/F;folder.mkdir(parents=True,exist_ok=True)
    concrete=f'PairedConcrete{O}'
    ns=f'RectangularH3.SmallWide.Paired186.Input{F}.R{g}.Overlap{s}'
    names=['Receiver','Succ1','Donor1','Tail1','Succ2','Donor2','Tail2']
    chart_modules=q['checked_chart_modules']
    assert len(chart_modules)==len(names)
    deps=[[],[],['Succ1'],['Donor1'],[],['Succ2'],['Donor2']]
    expressions=[
        (f'raw.submatrix (lab roster {g}) id',f'(frameR{g} {g}).symm'),
        ('raw.submatrix chart₁.succ id','chart₁.es'),
        ('(raw.submatrix chart₁.owner id * normalizedFrame chart₁.es Succ1.chart.upper)ᵀ','chart₁.ed'),
        ('(normalizedFrame chart₁.ed Donor1.chart.upper).submatrix chart₁.earlier id','chart₁.et'),
        ('raw.submatrix chart₂.succ id','chart₂.es'),
        ('(raw.submatrix chart₂.owner id * normalizedFrame chart₂.es Succ2.chart.upper)ᵀ','chart₂.ed'),
        ('(normalizedFrame chart₂.ed Donor2.chart.upper).submatrix chart₂.earlier id','chart₂.et')]
    def mod(n):return f'PairedBind{O}{n}'
    imports='open Matrix RectangularH3.Packet\nopen RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split186\nopen RectangularH3.SmallWide.RepChart153\nopen RectangularH3.SmallWide.Split188\n'
    for name,D,ds,(mat,E) in zip(names,chart_modules,deps,expressions):
        pars=[f'import {m}' for m in [concrete,D,*map(mod,ds)]]
        (folder/(mod(name)+'.lean')).write_text('\n'.join(pars)+f"""

namespace {ns}.{name}
{imports}
noncomputable section
abbrev raw := point.map (Int.castRingHom (ZMod 65521))
abbrev source := {mat}
abbrev frame := {E}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 5000000 in
private theorem pivotExact : pivotLeft source frame = matrixOf {D}.pivot := by
  have h : ∀ i j, pivotLeft source frame i j = matrixOf {D}.pivot i j := by
    decide +kernel
  exact Matrix.ext h

set_option maxRecDepth 2048 in
set_option maxHeartbeats 5000000 in
private theorem restExact : pivotRight source frame = matrixOf {D}.rest := by
  have h : ∀ i j, pivotRight source frame i j = matrixOf {D}.rest i j := by
    decide +kernel
  exact Matrix.ext h

noncomputable def chart : CheckedNormalizedChart194 source frame :=
  {D}.bound source frame pivotExact restExact

#print axioms chart
end
end {ns}.{name}
""")
    numeric=f'OverlapNumeric{O}'
    (folder/(mod('Rank')+'.lean')).write_text('\n'.join([f'import {numeric}','import Mathlib.Tactic.NormNum.Prime',*[f'import {mod(n)}' for n in names]])+f"""

namespace {ns}
{imports}
open RectangularH3.SmallWide.Paired186
noncomputable section

local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩
abbrev raw := point.map (Int.castRingHom (ZMod 65521))

def first : CheckedTicketCharts194 raw chart₁ :=
  ⟨Succ1.chart,Donor1.chart,Tail1.chart⟩

def second : CheckedTicketCharts194 raw chart₂ :=
  ⟨Succ2.chart,Donor2.chart,Tail2.chart⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 5000000 in
theorem finalReadback : matrixOf {numeric}.normalizedMatrix =
    normalizedSeat raw (frameR{g} {g}).symm pure first.rows second.rows order Receiver.chart.upper := by
  have h : ∀ i j, matrixOf {numeric}.normalizedMatrix i j =
      normalizedSeat raw (frameR{g} {g}).symm pure first.rows second.rows order Receiver.chart.upper i j :=
    by decide +kernel
  exact Matrix.ext h

theorem exactRank : Rank :=
  rank_of_checked_overlap194 raw (lab roster {g}) (frameR{g} {g}).symm pure
    chart₁ chart₂ order Receiver.chart first second _ {numeric}.normalized_rank finalReadback

#print axioms exactRank
end
end {ns}
""")
for a,b,c,r in sorted({tuple(q['format']) for q in allw}):
    f=f'A{a}B{b}C{c}'
    d=x.out/f
    ms=[q for q in allw if q['format']==[a,b,c,r]]
    ns=f'RectangularH3.SmallWide.Paired186.Input{f}'
    source='\n'.join([f'import PairedOverlapRankGrid{f}',*
        (f'import PairedBind{f}R{q["receiver"]}S{q["seat"]}Rank' for q in ms)])
    source+=f"""

namespace {ns}
open RectangularH3.EarlyTransport46
theorem exact_overlap_grid195 : GridSpan {a} {b} {c} (expected {a} {b} {c}) :=
  grid_of_overlap_ranks {{
"""+'\n'.join(f'  r{q["receiver"]}s{q["seat"]} := R{q["receiver"]}.Overlap{q["seat"]}.exactRank' for q in ms)+f"""
  }}

#print axioms exact_overlap_grid195
end {ns}
"""
    (d/f'PairedExactOverlapGrid{f}195.lean').write_text(source)
print(f'Drafted {8*len(allw)} chart/rank modules and 5 unconditional grid candidates; not tested')
