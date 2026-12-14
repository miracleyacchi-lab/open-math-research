"""Generate the rectangular proof drafts and check their sizes
and static syntax. The slices require independent elaboration under their
actual parent imports before they can be considered submission candidates.
"""
from assemble_parent import HERE,BASE,TARGET,sha,blob,clean
from pathlib import Path
import re,argparse,json,shutil,subprocess,tempfile

names={'ResearchVerification':'Rct','Friedland':'Frl','RectH2':'R2g','OrderedPathWitness':'OPW','CommonFloor':'CFa','WeightedMoments':'WMt','PartialTangent':'PTg','RegularRightChart':'RRc','UnequalFloorWitness':'UFw','DenseSupportWitness':'DSw','LocalParameters':'LPr','ActualGenericCompletion':'AGc','TriangularPoleInterpolation':'TPi','BinaryDetector':'BDt','ActualSupportRank':'ASr','FourierMatching':'FMc','TriangularLeftChart':'TLc','TriangularRightChart':'TRc','PolynomialRightChart':'PRc','ProjectedOwners':'POw','LagrangeRightChart':'LRc','LeftStackedRank':'LSr','JointEvaluationChart':'JEc','FiniteDeformation':'FDe','EvaluationChart':'EVc','ResidualFactorization':'RFa','FourierPoles':'FPo','DirectCapacity':'DCp','LocalPathWitness':'LPw','FourierParameters':'FPa','TerminalValues':'TVa','WitnessConstruction':'WCt'}

local_names={'ActualGenericCompletion','ActualNormalProjection','ActualPathBlocks','ActualSupportRank','AdjacentCross','AdjacentPlane','AdjacentSeeds','AdjacentWidth','AlignedSingleProduct','AllocatedInterpolation','BinaryDetector','BinaryExtension','CanonicalMatrix','CastlingIdentity','Chain','ChartFactorBases','CommonFloor','ConormalElimination','ConormalFiniteLift','CrossOpen','DenseInverseLift','DenseSupportMoments','DenseSupportWitness','DiagonalCompletion','DiagonalDetector','DiagonalEvaluation','DirectCapacity','EvaluationChart','FiniteDeformation','FourierCyclicOrder','FourierCyclicSwap','FourierMatching','FourierMinor','FourierPoles','FourierUncrossing','GapBound','GeneralDirectionLift','GenericRankOpen','GroupedPathKernel','JointEvaluationChart','JointWitness','LagrangeRightChart','LaurentProjection','LeftKernel','LeftRankOpen','LeftStackedRank','LinearRado','LocalParameters','LocalPathWitness','LoewnerNormal','MatrixPencilLift','NarrowStrip','OrderedPathWitness','OuterRange','PaperAssembly','PartialTangent','PathDimensions','PathPencil','PoleCompression','PoleFinitePerturbation','PoleInterpolation','PoleQuartic','PoleRepairLift','PolynomialRightChart','ProjectedOwners','RationalPoleProjection','RegularRightChart','ResidualFactorization','RightChartPermutation','RightStackedRank','SecondaryArithmetic','SecondaryPencil','SelectedPole','SharedColumnGluing','SharedColumnOpen','SharedWeightOpen','SlotWidth','Spectral','SupportDimension','SupportRankBridge','SupportedGluing','TriangularLeftChart','TriangularPoleInterpolation','TriangularRightChart','TwinWidth','UnequalFloorWitness','VariableWidth','WeightedMoments'}
def strip_empty_opens(text):
    present=set(re.findall(r'^namespace (?:\w+\.)*(\w+)$',text,re.M))
    missing=local_names-present
    def trim(m):
        words=m[0].split()
        if not missing.intersection(words):return m[0]
        kept=[s for s in words[1:] if s not in missing]
        return 'open '+' '.join(kept) if kept else ''
    return re.sub(r"^open (?!scoped )\w+(?:[ \t]+\w+|\n  [A-Z]\w*)*(?=$)",trim,text,flags=re.M)

def reduce_names(text):
 for n,r in names.items():
  if not re.search(r'^namespace (?:\w+\.)*'+n+r'(?:\.|$)',text,re.M):continue
  if not re.search(r'\b'+r+r'\b',text):
   text=re.sub(r'\b'+n+r'\b',r,text)
 return text

def prune_orphans(text):
    """Keep all mathematical declarations. A scoped 'in' command must have
    a body. A selective open can be dropped if none of its names occur
    anywhere else, even when the enclosing namespace itself was retained.
    """
    text=re.sub(r'^variable \[NeZero A\] in\n(?=end )','',text,flags=re.M)
    for line in re.findall(r'^open (?:ConormalElimination|ConormalFiniteLift) \([\w ]+\)$',text,re.M):
        keys=line.split('(')[1][:-1].split()
        if all(len(re.findall(r'\b'+key+r'\b',text))==1 for key in keys):
            text=text.replace(line+'\n','')
    label='variable (L:I→Matrix W (Input s) ℂ) (lam:I→ℂ)\n'
    if len(re.findall(r'\bInput\b',text))==1 and label+'end\n' in text:
        text=text.replace(label+'end\n','end\n')
    return text

def build(row,work):
    text=row['start']
    for m,ranges in row['pieces']:
        f=(HERE/(m[1:]+'.lean')) if m.startswith(('@','!')) else (work/(m+'.lean'))
        body=f.read_text()
        if m.startswith('@'):body=body[body.index('namespace ResearchVerification'):]
        ls=[s for s in re.sub(r'/-.*?-/|--[^\n]*','',body,flags=re.S).splitlines()
            if s.strip() and not s.startswith('#')]
        slab='\n'.join(s for a,b in ranges for s in ls[a:b])+'\n'
        text+='section\n'+clean(slab)+'end\n'
    text=prune_orphans(strip_empty_opens(text))
    if row['shorten']:text=reduce_names(text)
    text+=row['end']
    if sha(text.encode())!=row['sha256']:raise ValueError('Dependency slice changed '+row['sha256'])
    return text

def generate(work,dest,up,zero=False):
    info=json.loads((BASE/'partial/evidence/manifest.json').read_bytes())
    prefix='zero_' if zero else ''
    recipes=json.loads((HERE/(prefix+'pieces.json')).read_bytes())
    report={'upstream':info['upstream'],'mode':'--batch-lint-only','files':{}}
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp)
        for name,oid in info['official_inputs'].items():
            data=(up/name).read_bytes()
            if blob(data)!=oid:raise ValueError('Upstream mismatch '+name)
            (p/name).parent.mkdir(exist_ok=True,parents=True)
            (p/name).write_bytes(data)
        if (up/'tools/large_proofs.txt').is_file():
            shutil.copyfile(up/'tools/large_proofs.txt',p/'tools/large_proofs.txt')
        (p/'proofs').mkdir(exist_ok=True)
        (p/'reductions').mkdir(exist_ok=True)
        for f in [BASE/'partial/reductions'/(TARGET+'.R2.lean'),*sorted((HERE/'reductions').glob(TARGET+'.R2.H?.*.lean'))]:
            shutil.copyfile(f,p/'reductions'/f.name)
        for name,row in recipes.items():
            raw=build(row,work).encode()
            (p/name).write_bytes(raw)
            r=subprocess.run(['bash','tools/check.sh',name,'out.json','--batch-lint-only'],cwd=p)
            verdict=json.loads((p/'out.json').read_bytes())
            if r.returncode or not verdict['ok'] or verdict['file']!=name:
                raise ValueError((name,verdict['errors']))
            report['files'][name]=dict(sha256=sha(raw),bytes=len(raw),lint=True)
            (dest/name).parent.mkdir(exist_ok=True,parents=True)
            (dest/name).write_bytes(raw)
            print(name,len(raw))
    (dest/(prefix+'slice_lint.json')).write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    p.add_argument('dest',type=Path)
    p.add_argument('--upstream',type=Path,required=True)
    p.add_argument('--zero',action='store_true')
    a=p.parse_args()
    generate(a.work,a.dest,a.upstream,a.zero)
