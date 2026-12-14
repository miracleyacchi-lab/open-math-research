"""Record the exact local source and imports for a reproducible analysis of the combined drafts."""
from pathlib import Path
import json,re,sys,hashlib
work=Path(sys.argv[1])
def closure(m):
    seen={}
    def visit(n):
        if n in seen or n.startswith(('Mathlib','Lean.','Std.')):return
        path=work/(n+'.lean')
        code=path.read_bytes()
        seen[n]=(len(code),hashlib.sha256(code).hexdigest())
        for c in re.findall(r'^import ([\w.]+)',code.decode(),re.M):visit(c)
    visit(m)
    return seen
def size(m):
    files=closure(m)
    return dict(modules=len(files),source_bytes=sum(v[0] for v in files.values()),fingerprint=hashlib.sha256(json.dumps(files,sort_keys=True).encode()).hexdigest())
data={m:size(m) for m in ['FriedlandH2','ChainCore','Axes','Finite85','Joint85','PathCoker','PathEntries','ThirdPole','Joint63','PairedRepair','PairedPaths','ActualPaths','TargetChunks','ChunkDot','InverseBands','ColumnBands','PanelSplit','PanelWalk','TreeDot','LinearDot','SparseDot','FinIntervals','ProductWindow','PanelSound','SeedAssembly','RectangularH2','StructuredResponse','LeftSamples','KernelScatter','RectSound','MarkBridge','PoleLimit','RectRows','BasisLimit','SeedConnection','MarkCell','SharedComplete','SharedCauchy','Window','NumericSound','TemplateRestriction','NumericRows','JumpKernel','ExtraComplete','SparseCore','ExtraInterpolation','FactorProjection','SparseProduct','PoleRows','AntiForm','MomentShift','CoreSplit','FullRoute','SplitGates','CoreCompression','BlockGate','PartialChart','Square61','CommonLift','ProjectedOwners','SeedFamily','ScreenTests','QuotientBlocks','SquareTemplates','SquarePivot','HeadSchurUniform','HeadSchur','StripComplete','MixedWitness','RealizeDonors','ReadDonors','DonorSample','PinnedOpen','SharedLabels','MixedChord','DonorLift','Trial13','Head13Slices','JointBudget','JointPaths','AllPathSizes','ChartDimensions','FullPathChart','PathsToChart','AllProjections','DonorProjection','Head13Words','Joint61','PureCoordinates','BlockKernel','PureSlices','Head13Reduction','CrossVerified','EndpointAction','ChosenEndpoints','RectProduct','ProductBridge','CrossComputations','FillLabels','SparseGrid7','SparseGrid9','SparseGrid11','NearSpectrum','PowerTransfer','SeparateDonors','PathAgreement','Terminal','Unbalanced','Joint66','SegmentedFrontier','PaperSplit','ReverseRegion','SquareAll','SquareFrontier','Legacy66','RectExact','RectAll']}
print(json.dumps(data,indent=2))
