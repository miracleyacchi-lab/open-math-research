"""Assemble the proof bodies in dependency order, preserving section boundaries."""
from pathlib import Path
import sys, re
ROOT=Path(__file__).resolve().parent
def read(mod):
    for folder in ('base','current','integration'):
        p=ROOT/folder/(mod+'.lean')
        if p.exists(): return p.read_text()
    raise ValueError(mod)
def grouped(name, imports, mods):
    chunks=[''.join('import '+i+'\n' for i in imports.split())]
    for mod in mods.split():
        txt=read(mod)
        txt=re.sub(r'^import .*\n','',txt,flags=re.M)
        if name in ('RectAll','RectBundle') and mod=='FourierRepair':
            txt=re.sub(r'([≤≥<>])(?=[A-Za-z])',r'\1 ',txt)
        if name=='RectBundle' and mod=='RectOpen':
            # SquareNew already provides these four sections. Keep the actual
            # proof uses intact, so the kernel checks the imported interfaces.
            for start,end in [('BoundedGrid.Grid','BoundedGrid'),('GroupedCollisionGlue',)*2,
                              ('CommonBorderGlue',)*2,('TensorBorderGlue',)*2]:
                left='section\nnamespace ResearchVerification.Friedland.'+start+'\n'
                right='end ResearchVerification.Friedland.'+end+'\nend\n'
                assert txt.count(left)==txt.count(right)==1
                txt=txt[:txt.index(left)]+txt[txt.index(right)+len(right):]
        chunks.append('\nsection\n/- '+mod+'.lean -/\n'+txt+'\nend\n')
    (out/(name+'.lean')).write_text(''.join(chunks))
if __name__=='__main__':
    out=Path(sys.argv[1])
    out.mkdir(parents=True,exist_ok=True)
    grouped('RectCoordinates','RectOpen','Compression ActualCauchy QuarticReal LeftRead AtPoint FitChart FittedGeneric CrossOpen SampleOpen FitNodes JointChord AvoidPoles SlotLift FreeSlots')
    grouped('CheckSmallA','Binary','CheckBin648 CheckBin729 CheckBin800 CheckBin900 CheckBin1000 CheckBin1089 CheckBin1296 CheckBin1331 CheckBin1584 CheckBin1728')
    checks=['CheckBin1800','CheckBin2025','CheckBin2048','CheckBin2197',
            'Diag2352','Diag2475','Diag2548','Diag2560','Minor2744']
    for mod in checks: grouped('Archived'+mod,'Binary',mod)
    grouped('CheckClip','Binary','Clip16 Sweep16 Short2816')
    from finite.segments import generate, respace_wide
    generate(out,['CheckClip','ArchivedDiag2548','ArchivedDiag2560','ArchivedMinor2744'])
    grouped('LiftOriginal','SquareNew Binary','LiftTwo MaskedLift')
    for n in (2890,2916,2925,3150,3179,3328,3375,3468,3584,3757,3969,4046,4212):
        grouped('Old'+str(n),'Binary','Cut'+str(n))
    (out/'Digits.lean').write_text('import Binary\n')

    # Import exactly one copy of the official definitions, the list of 107 formats
    # and the binary verifier. The small-axis part uses theorems in SquareNew.
    table=read('AnchorTable')
    table=table[table.index('namespace ClosedAxes'):]
    table=table.replace('ClosedAxes','SourceAxes')
    table='namespace ResearchVerification.Friedland.SquareH2\n'+table
    imports='SquareNew BothReductions'
    def body(mod):
        return re.sub(r'^import .*\n','',read(mod),flags=re.M)
    def spaced(txt):
        # Mathlib declares multi-character notation such as ≤m and ≤s.
        return re.sub(r'([≤≥<>])(?=[A-Za-z])',r'\1 ',txt)
    def sections(*xs):
        return ''.join('\nsection\n'+spaced(x)+'\nend\n' for x in xs)
    def header(names):
        return ''.join('import '+x+'\n' for x in names.split())
    (out/'AxisTables.lean').write_text(header(imports)+sections(table,body('Intervals'),body('Widths')))
    cov=read('Coverage')
    cov=cov[cov.index('namespace ResearchVerification.Friedland.SquareH2.Additional'):]
    small=read('Flatsq').split('theorem OMA.solution :',1)[1]
    small='theorem OMA.solution :'+small
    cuts=' '.join(re.findall(r'^import (Cut\d+)',read('Coverage'),re.M))
    (out/'JoinedCoverage.lean').write_text(header('LiftOriginal AxisTables '+cuts)+sections(small,cov))
    (out/'JoinedReceivers.lean').write_text(header('AxisTables')+sections(body('Receivers')))

    # Recover the original proofs of the 33 inputs, without the solver for
    # unrelated Gram matrices. Lean checks the 107 to 74 index map below.
    oldnames=['CheckSmallA','CheckClip']+['Archived'+m for m in checks]+['Old'+str(i) for i in
      (2890,2916,2925,3150,3179,3328,3375,3468,3584,3757,3969,4046,4212)]
    old=header('LiftOriginal '+' '.join(oldnames))
    ns='ResearchVerification.Friedland.SquareH2.Collected'
    old+='namespace '+ns+'\nopen SquareWidthAnchors _root_.Friedland.Binary\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
    found=[]
    for name in ['Smaller','Further','Trim','Decide89','Fixed88','Fixed87','Fixed75','Fixed74']:
        for match in re.finditer(r'(?ms)^theorem ((?:rank|witness|big)\d+) : BoundedSquare (\d+) (\d+) :=.*?(?=\n\n)',read(name)):
            decl,a,m=match.groups()
            if any(t[0]==decl for t in found):continue
            found.append((decl,int(a),int(m)))
            old+=match.group(0)+'\n\n'
    assert len(found)==33,len(found)
    old+='end '+ns+'\n'
    (out/'ArchivedProofs.lean').write_text(old)
    (out/"Wide4212.lean").write_text(respace_wide((out/"Old4212.lean").read_text()))
    segmented=old.replace("import Old4212\n","import Wide4212\n")
    for name in ('CheckClip','ArchivedDiag2548','ArchivedDiag2560','ArchivedMinor2744'):
        segmented=segmented.replace('import '+name+'\n','import Part'+name+'\n')
    (out/'SegmentedProofs.lean').write_text(segmented)
    # Each reference also has a kernel proof of equality with the original pair.
    dispatch=header('JoinedCoverage')
    dispatch+='namespace '+ns+'\nopen SquareWidthAnchors Additional\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
    dispatch+='def known : Array (ℕ × ℕ) := #['+','.join(f'({a},{m})' for _,a,m in found)+']\n'
    dispatch+='def knownAt (i : Fin 33) := known[i.val]?.getD (0,0)\n'
    dispatch+="""
theorem accounting : ∀ i : Fin 107,
    (∃ j, SourceAxes.item i = knownAt j) ∨
    (∃ j, SourceAxes.item i = Fixed74.pair j) := by decide +kernel

def Known := ∀ j, BoundedSquare (knownAt j).1 (knownAt j).2
def OriginalWidth := ∀ a : ℕ, 8 ≤ a → ∀ m : ℕ, a ≤ m →
    (∀ i, ((SourceAxes.item i).1=a ∧ (SourceAxes.item i).2 ≤ m ∧
      (SourceAxes.item i).2%2=m%2 ∧
      expected a m=expected a (SourceAxes.item i).2+a*((m-(SourceAxes.item i).2)/2)) →
      BoundedSquare a (SourceAxes.item i).2) → BoundedSquare a m

theorem width (ho : OriginalWidth) (hk : Known) : WidthStep := by
  intro a m ha hm h
  apply ho a ha m hm
  intro i
  rcases accounting i with ⟨j,hj⟩|⟨j,hj⟩
  · rw [hj]
    intro h
    exact h.1 ▸ hk j
  · rw [hj]
    exact h j
#print axioms accounting
#print axioms width
"""
    dispatch+='end '+ns+'\n'
    (out/'Accounting.lean').write_text(dispatch)
    final=header('Accounting ArchivedProofs Axes')
    final+='namespace '+ns+'\nopen SquareWidthAnchors Additional\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
    final+='theorem checked : Known := by\n  intro j\n  fin_cases j\n'
    for nm,a,m in found:
        final+=f'  · exact {nm}\n'
    final+="""
theorem complete_width : WidthStep := width ClosedAxes.by_width checked

theorem remaining :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 ↔
      smallTarget ∧ highTarget := square_split complete_width

theorem high_outside (a m : ℕ) (ha : 14 ≤ a) (hm : a ≤ m)
    (h : ∀ j, large j ≠ (a,m)) : BoundedSquare a m :=
  outside_table complete_width a m ha hm h

#print axioms checked
#print axioms complete_width
#print axioms remaining
#print axioms high_outside
"""
    (out/'SquareFrontier.lean').write_text(final+'end '+ns+'\n')

    (out/'SegmentedFrontier.lean').write_text(
        (out/'SquareFrontier.lean').read_text().replace('import ArchivedProofs','import SegmentedProofs'))

    # A standalone reading and compilation unit for the rectangular proof.
    # The official export is subject to its own per-file checks.
    rc=['UpBoth','BothReductions','RectOpen','OpenCheck',
        'Compression','ActualCauchy','QuarticReal','LeftRead','AtPoint','FitChart',
        'FittedGeneric','CrossOpen','SampleOpen','FitNodes','JointChord','AvoidPoles',
        'SlotLift','FreeSlots','FourierRepair','CauchyInterpolation','Separate',
        'FullPole','RectFrontier','RectExact','TwoPole','ReverseRegion','PaperSplit']
    secondary=['SecondaryArithmetic','Contraction','MiddleChoice','HighLow']
    imports=sorted({m for mod in secondary for m in
        re.findall(r'^import (Mathlib[.][\w.]+)',read(mod),re.M)})
    grouped('Secondary',' '.join(imports),' '.join(secondary))
    # Keep §§3–4 as a separate section until their remaining geometric
    # hypotheses can be proved. No use of them as an axiom in after_split.
    chain=['AntiPrimary','AntiShort','AntiCorrect','AntiSpecialize','AntiRank']
    grouped('ChainCore','FourierRepair',' '.join(chain))
    # Use the original finite pair and theorems, with only their required imports.
    path=read('RectOpen')
    first='section\nnamespace ResearchVerification.Friedland.RectH2.PathPencil\n'
    last='end ResearchVerification.Friedland.RectH2.PathDimensions\nend\n'
    assert path.count(first)==path.count(last)==1
    core=path[path.index(first):path.index(last)+len(last)]
    (out/'CorePath.lean').write_text('import AntiProject\n'+core+body('PathProjection'))
    extension=['PathEntries','PathCoker','ProjectedArray','PathSizes','PathFamily','PathMaps',
               'PathOutputs','PathLift','PathConstruction','Terminal']
    # One independent reading and verification unit with the original imports.
    grouped('PairedPaths','PairedRepair AntiProject',' '.join(['PathProjection']+extension+['PathAgreement']))
    paired=out/'PairedPaths.lean'
    paired.write_text(paired.read_text().replace('import AntiProject\n','import AntiProject\nset_option synthInstance.maxHeartbeats 260000\n'))
    extra=out/'Unbalanced.lean'
    chunks=[read('FourierRepair')]
    for mod in chain+['AntiProject','PathProjection']+extension:
        if mod=='PathProjection':chunks.append(core)
        chunks.append('section\n/- '+mod+'.lean -/\n'+body(mod)+'\nend\n')
    extra.write_text('\n'.join(chunks))
    rc.extend(secondary+chain+['AntiProject','PathProjection']+extension)
    grouped('RectAll','Mathlib',' '.join(rc))
    grouped('RectBundle','SquareNew BothReductions',' '.join(rc[2:]))

    # The joined module imports SquareNew's shared sections once.
    bundle=(out/'RectBundle.lean').read_text()
    def boundary(name):
        return bundle.index('section\n/- '+name+'.lean -/')
    shared=bundle[:boundary('FourierRepair')]+bundle[boundary('Separate'):boundary('SecondaryArithmetic')]
    (out/'SharedRect.lean').write_text('import CauchyInterpolation\n'+shared)
