"""Generate the rectangular proof drafts and check their sizes
and static syntax. The slices require independent elaboration under their
actual parent imports before they can be considered submission candidates.
"""
from assemble_parent import HERE,BASE,TARGET,sha,blob,clean
from pathlib import Path
import re,argparse,json,shutil,subprocess,tempfile

names={'ResearchVerification':'Rct','Friedland':'Frl','RectH2':'R2g','OrderedPathWitness':'OPW','CommonFloor':'CFa','WeightedMoments':'WMt','PartialTangent':'PTg','RegularRightChart':'RRc','UnequalFloorWitness':'UFw','DenseSupportWitness':'DSw','LocalParameters':'LPr','ActualGenericCompletion':'AGc','TriangularPoleInterpolation':'TPi','BinaryDetector':'BDt','ActualSupportRank':'ASr','FourierMatching':'FMc','TriangularLeftChart':'TLc','TriangularRightChart':'TRc','PolynomialRightChart':'PRc','ProjectedOwners':'POw','LagrangeRightChart':'LRc','LeftStackedRank':'LSr','JointEvaluationChart':'JEc','FiniteDeformation':'FDe','EvaluationChart':'EVc','ResidualFactorization':'RFa','FourierPoles':'FPo','DirectCapacity':'DCp','LocalPathWitness':'LPw','FourierParameters':'FPa','TerminalValues':'TVa','WitnessConstruction':'WCt'}
def reduce_names(text):
 for n,r in names.items():
  if not re.search(r'^namespace (?:\w+\.)*'+n+r'(?:\.|$)',text,re.M):continue
  if not re.search(r'\b'+r+r'\b',text):
   text=re.sub(r'\b'+n+r'\b',r,text)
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
