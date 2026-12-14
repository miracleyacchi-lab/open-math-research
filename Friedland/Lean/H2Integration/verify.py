"""Run from a Lean 4.33.1 environment with the pinned Mathlib on LEAN_PATH."""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess as sub, sys
from assemble import ROOT

def sha(data): return hashlib.sha256(data).hexdigest()
def run(args,**kw): return sub.run(args,check=True,**kw)
def substitute_pure_heads(text):
    """Keep the order and all types of the original 66 references."""
    for a,m in ((11,36),(13,55)):
        name=f'HeadCoreAnchor{a}_{m}'
        imp=f'import Reuse{name}\n'
        term=f'.SquareH2.{name}.square\n'
        if text.count(imp)!=1 or text.count(term)!=1:
            raise ValueError('Unexpected reference to '+name)
        text=text.replace(imp,'').replace(term,f'.SquareH2.PureSlices.pure{a}\n')
    return 'import PureCoordinates\n'+text

def main():
    pa=argparse.ArgumentParser(description=__doc__)
    pa.add_argument('target', choices=['targetChunks','chunkDot','inverseBands','columnBands','panelsplit','panelWalk','treeDot','linearDot','sparseDot','intervals','productWindow','panelSound','seedAssembly','rectEndpoint','structuredResponse','leftSamples','kernelScatter','rectSound','markBridge','poleLimit','rectRows','basisLimit','seedConnection','markCell','sharedComplete','sharedCauchy','window','numericSound','templateRestriction','numericRows','jumpKernel','extraComplete','sparseCore','extraInterpolation','factorProjection','sparseProduct','poleRows','antiForm','momentShift','coreSplit','fullRoute','splitGates','coreCompression','blockGate','partialChart','square61','commonLift','projectedOwners','seedFamily','screenTests','quotientBlocks','squareTemplates','squarePivot','headSchurUniform','headSchur','stripComplete','mixedWitness','realizeDonors','readDonors','donorSample','pinnedOpen','sharedLabels','chordMixed','donorLift','head13trial','head13complete','head13first','head13slices','jointbudget','jointpaths','allsizes','dimensions','fullchart','chart','tablepaths','projection','head13words','joint61','pure','blocks','pureslices','head13products','crossverified','endpoints','chosen','products','rectproduct','wordchecks','actualpaths','paired','pairedpaths','joint63','label','sparse7','sparse9','sparse11','sparse','donors','power','pole','agreement','near','third','unbalanced','joint66','segmented','paths','joint85','finite85','chain','axes','secondary','rect','square','frontier','flat','all','emit','one','accounts','reuse','combined','grid','head13','plan','table','pair','reverse','light','transfer','packet','prefix7','test7','rowproof','split'])
    pa.add_argument('--build', type=Path, default=ROOT/'.h2-build')
    pa.add_argument('--kernel',action='store_true',help='recheck every module with leanchecker')
    pa.add_argument('--pure-heads',action='store_true',
                    help='Use the common proof with no marks for the (11,36) and (13,55) widths')
    pa.add_argument('--packed-grid', action='store_true',
                    help='Use the alternative product check on the same three selected minors')
    pa.add_argument('--sparse-grid',action='store_true',
                    help='Check the three full grid cells by summing only the supported terms')
    pa.add_argument('--row-grid',action='store_true',
                    help='Check the candidate inverses in independent packets of 8 rows')
    pa.add_argument('--keep-going',action='store_true',
                    help='After a check fails, verify independent modules and report every blocked import')
    args=pa.parse_args()
    if sum([args.packed_grid,args.row_grid,args.sparse_grid])>1:pa.error('Choose one grid route')
    work=args.build.resolve()
    work.mkdir(parents=True,exist_ok=True)
    for folder in ('base','current','integration'):
        for f in (ROOT/folder).glob('*.lean'):
            (work/f.name).write_bytes(f.read_bytes())
    run([sys.executable,'-B',str(ROOT/'assemble.py'),str(work)])
    sparse=args.target in ('sparse7','sparse9','sparse11','sparse','seedAssembly','markBridge','seedConnection','templateRestriction','sparseCore','coreSplit','square61','jointbudget','jointpaths','joint61','joint63')
    if sparse or args.sparse_grid:
        sizes=[args.target[6:]] if args.target in ('sparse7','sparse9','sparse11') else []
        run([sys.executable,'-B',str(ROOT/'finite/sparse_grid.py'),str(work),*sizes])
    if args.target in ('head13trial','head13first','head13complete','head13slices','crossverified','head13products','head13words','headSchur','headSchurUniform','emit','products','wordchecks','sparse7','sparse9','sparse11','sparse','seedAssembly','markBridge','seedConnection','templateRestriction','sparseCore','coreSplit','square61','jointbudget','jointpaths','joint61','joint63','grid','reuse','combined','head13','plan','all','table','pair','light','transfer','packet','prefix7','test7','rowproof'):
        from legacy import prepare
        prepare(work)
        if args.pure_heads:
            f=work/'Legacy66.lean'
            f.write_text(substitute_pure_heads(f.read_text()))
        if args.target in ('head13trial','head13first','head13complete','head13slices','crossverified','head13products','head13words','headSchur','headSchurUniform','wordchecks','plan','emit'):
            run([sys.executable,'-B',str(ROOT/'finite/cross_words.py'),str(work)])
        if args.sparse_grid:
            f=work/'Legacy66.lean'
            text,n=re.subn(r'(?m)^import Grid(7|9|11)$', r'import SparseGrid\1',f.read_text())
            text,k=re.subn(r'\.GridAnchor(7|9|11)\.square',r'.SparseCell\1.square',text)
            if n!=3 or k!=3:raise RuntimeError('Grid dependencies have changed')
            f.write_text(text)
        if args.packed_grid:
            f=work/'Legacy66.lean'
            text,n=re.subn(r'(?m)^import Grid(7|9|11)$', r'import Light\1', f.read_text())
            if n!=3:raise RuntimeError('The three grid sources changed')
            f.write_text(text)
        if args.row_grid or args.target in ('packet','prefix7','test7'):
            exe=[sys.executable,'-B',str(ROOT/'finite/pack_grid.py'),str(work)]
            run(exe+(['7'] if args.target in ('test7','prefix7') else []))
            if args.row_grid:
                f=work/'Legacy66.lean'
                text,n=re.subn(r'(?m)^import Grid(7|9|11)$', r'import MiniWitness\1', f.read_text())
                if n!=3:raise RuntimeError('The three grid sources changed')
                f.write_text(text)
    if args.target in ('head13complete','head13first','head13trial','emit','plan'):
        run([sys.executable,'-B',str(ROOT/'finite/head_pack.py'),str(work)])
        run([sys.executable,'-B',str(ROOT/'finite/head_columns.py'),str(work)])
    if args.target=='emit': return
    if args.target=='plan':
        seen=set()
        def scan(m):
            if m in seen or m.startswith(('Mathlib','Lean.','Std.')):return
            seen.add(m)
            text=(work/(m+'.lean')).read_text()
            for c in re.findall(r'^import ([\w.]+)',text,re.M):scan(c)
        for m in ('RectExact','ReverseRegion','PaperSplit','SquareAll','FriedlandH2'):
            seen.clear()
            scan(m)
            print(m, len(seen), 'source modules',sum((work/(i+'.lean')).stat().st_size for i in seen),'bytes')
        return
    version=sub.check_output(['lean','--version'],text=True)
    print(version.strip(),flush=True)
    if 'version 4.33.1,' not in version: raise SystemExit('Expected Lean 4.33.1')
    paths=[str(Path(p).resolve()) for p in os.getenv('LEAN_PATH','').split(os.pathsep) if p]
    os.environ['LEAN_PATH']=os.pathsep.join([str(work)]+paths)
    os.environ['LEAN_NUM_THREADS']='1'
    os.environ.setdefault('MIMALLOC_PURGE_DELAY','0')
    flags=['-j1','-DElab.async=false','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true']
    envkey=version+repr(flags)+repr(paths)
    visited={}
    failed,blocked={},{}
    def build(name):
        if name in visited:return visited[name]
        try:
            return check_module(name)
        except sub.CalledProcessError as e:
            if not args.keep_going:raise
            failed[name]=dict(tool=e.cmd[0],code=e.returncode)
            visited[name]=None
            print('FAILED',name,e.returncode,flush=True)
            return None
    def check_module(name):
        if name in visited:return visited[name]
        f=work/(name+'.lean')
        text=f.read_text()
        deps=re.findall(r'^import (\w[\w.]*)',text,re.M)
        own=[i for i in deps if not i.startswith(('Mathlib','Lean.','Std.'))]
        child=[build(i) for i in own]
        if None in child:
            blocked[name]=[i for i in own if visited[i] is None]
            visited[name]=None
            return None
        key=sha((envkey+text+repr(child)).encode())
        tag=work/(name+'.digest')
        log=work/(name+'.output')
        obj=work/(name+'.olean')
        if not (obj.exists() and log.exists() and tag.exists() and
                tag.read_text()==key+' '+sha(obj.read_bytes())+' '+sha(log.read_bytes())):
            print('Lean',name,flush=True)
            tag.unlink(missing_ok=True)
            with log.open('w') as fd:
                run(['lean',*flags,'-o',obj.name,f.name],cwd=work,stdout=fd,stderr=sub.STDOUT)
            tag.write_text(key+' '+sha(obj.read_bytes())+' '+sha(log.read_bytes()))
        if re.search(r'^#print axioms ',text,re.M):
            run([sys.executable,'-B',str(ROOT/'audit.py'),str(f),str(log)])
        if args.kernel or name in ends:
            ck=work/(name+'.kernel-ok')
            if not ck.exists() or ck.read_text()!=tag.read_text():
                print('Kernel',name,flush=True)
                run(['leanchecker',name],cwd=work)
                ck.write_text(tag.read_text())
        visited[name]=key
        return key
    groups={'targetChunks':['TargetChunks'],'chunkDot':['ChunkDot'],'inverseBands':['InverseBands'],'columnBands':['ColumnBands'],'panelsplit':['PanelSplit'],'panelWalk':['PanelWalk'],'treeDot':['TreeDot'],'linearDot':['LinearDot'],'sparseDot':['SparseDot'],'intervals':['FinIntervals'],'productWindow':['ProductWindow'],'panelSound':['PanelSound'],'seedAssembly':['SeedAssembly'],'rectEndpoint':['RectangularH2'],'structuredResponse':['StructuredResponse'],'leftSamples':['LeftSamples'],'kernelScatter':['KernelScatter'],'rectSound':['RectSound'],'markBridge':['MarkBridge'],'poleLimit':['PoleLimit'],'rectRows':['RectRows'],'basisLimit':['BasisLimit'],'seedConnection':['SeedConnection'],'markCell':['MarkCell'],'sharedComplete':['SharedComplete'],'sharedCauchy':['SharedCauchy'],'window':['Window'],'numericSound':['NumericSound'],'templateRestriction':['TemplateRestriction'],'numericRows':['NumericRows'],'jumpKernel':['JumpKernel'],'extraComplete':['ExtraComplete'],'sparseCore':['SparseCore'],'extraInterpolation':['ExtraInterpolation'],'factorProjection':['FactorProjection'],'sparseProduct':['SparseProduct'],'poleRows':['PoleRows'],'antiForm':['AntiForm'],'momentShift':['MomentShift'],'coreSplit':['CoreSplit'],'fullRoute':['FullRoute'],'splitGates':['SplitGates'],'coreCompression':['CoreCompression'],'blockGate':['BlockGate'],'partialChart':['PartialChart'],'square61':['Square61'],'commonLift':['CommonLift'],'projectedOwners':['ProjectedOwners'],'seedFamily':['SeedFamily'],'screenTests':['ScreenTests'],'quotientBlocks':['QuotientBlocks'],'squareTemplates':['SquareTemplates'],'squarePivot':['SquarePivot'],'headSchurUniform':['HeadSchurUniform'],'headSchur':['HeadSchur'],'stripComplete':['StripComplete'],'mixedWitness':['MixedWitness'],'realizeDonors':['RealizeDonors'],'readDonors':['ReadDonors'],'donorSample':['DonorSample'],'pinnedOpen':['PinnedOpen'],'sharedLabels':['SharedLabels'],'chordMixed':['MixedChord'],'donorLift':['DonorLift'],'head13trial':['Trial13'],'head13complete':['Head13Complete'],'head13first':['Head13ColumnsU0'],'head13slices':['Head13Slices'],'jointbudget':['JointBudget'],'jointpaths':['JointPaths'],'allsizes':['AllPathSizes'],'dimensions':['ChartDimensions'],'fullchart':['FullPathChart'],'chart':['PathsToChart'],'tablepaths':['AllProjections'],'projection':['DonorProjection'],'head13words':['Head13Words'],'joint61':['Joint61'],'pure':['PureCoordinates'],'blocks':['BlockKernel'],'pureslices':['PureSlices'],'head13products':['Head13Reduction'],'crossverified':['CrossVerified'],'endpoints':['EndpointAction'],'chosen':['ChosenEndpoints'],'products':['ProductBridge'],'rectproduct':['RectProduct'],'wordchecks':['CrossComputations'],'actualpaths':['ActualPaths'],'paired':['PairedRepair'],'pairedpaths':['PairedPaths'],'joint63':['Joint63'],'label':['FillLabels'],'sparse7':['SparseGrid7'],'sparse9':['SparseGrid9'],'sparse11':['SparseGrid11'],'sparse':['SparseGrid7','SparseGrid9','SparseGrid11'],'donors':['SeparateDonors'],'power':['PowerTransfer'],'pole':['PoleBridge'],'agreement':['PathAgreement'],'near':['NearSpectrum'],'third':['ThirdPole'],'head13':['ReuseHeadCoreAnchor13_23'],'unbalanced':['Unbalanced'],'joint66':['Joint66'],'segmented':['SegmentedFrontier'],'paths':['Terminal'],'joint85':['Joint85'],'finite85':['Finite85'],'chain':['AntiRank','ChainCore'],'axes':['Axes'],'split':['PaperSplit'],'secondary':['SecondaryArithmetic','HighLow','MiddleChoice','Secondary'],
            'packet':['MiniWitness7','MiniWitness9','MiniWitness11'],'test7':['MiniRow7B0'],
            'prefix7':['Prefix7'],
            'rowproof':['Rows1009','DirectTransfer','FastRows'],'light':['Light7','Light9','Light11'],'transfer':['PackedTransfer'],'pair':['FriedlandH2'],'reverse':['ReverseRegion'],'combined':['SquareAll'],'table':['LegacyTable'],'reuse':['Legacy66'],
            'grid':['Grid7','Grid9','Grid11'],'one':['RectAll'],'accounts':['Accounting','JoinedReceivers'],'rect':['RectExact'],'square':['SegmentedFrontier','JoinedReceivers'],
            'frontier':['RectFrontier'],'flat':['Exactsq','Exactrc','Coverage','Receivers','FourierRepair']}
    ends=groups[args.target] if args.target!='all' else groups['split']+groups['combined']
    for name in ends:build(name)
    report=dict(targets=ends,passed=[m for m,v in visited.items() if v is not None],
                failed=failed,blocked=blocked)
    (work/(args.target+'.report.json')).write_text(json.dumps(report,indent=2)+'\n')
    if failed or blocked:
        raise SystemExit(f'{len(failed)} failed and {len(blocked)} blocked. See {args.target}.report.json')
    print('Verified',ends,'via',len(visited),'modules. Read theorem types for remaining hypotheses.')
if __name__=='__main__':main()
