import re
from pathlib import Path

def emit(folder,sources):
    def body(s):
        return re.sub(r"(?m)^(?:import .*|#print axioms.*|set_option autoImplicit.*)$","",s).strip()
    sr,st,au=map(body,sources)
    top='ResearchVerification.Friedland.SquareH2'
    (folder/'Sparse.lean').write_text("import Close\n\n"+sr+"\n\n"+st+"\n")
    prefix=au[au.index('namespace '):au.index('set_option maxRecDepth')]
    for i in range(12):
        start=au.index('theorem unit'+str(i)+' ')
        start=au.rindex('set_option maxRecDepth',0,start)
        theorem=au[start:au.index('\n\n',start)]
        (folder/f'Unit{i}.lean').write_text("import Sparse\n\n"+prefix+theorem+f'\n\nend {top}.AllJetUnits\n')
    units=au[au.index('theorem units :'):]
    (folder/'AllUnits.lean').write_text(''.join(f'import Unit{i}\n' for i in range(12))+
        '\n'+prefix+units+f'\n\nnamespace {top}.DiagonalStack\n\ntheorem exact_of_stack (H : Entries) : H2AnchorEquivalence.H2Exact :=\n  exact_of_units H AllJetUnits.units\n\nend {top}.DiagonalStack\n')
if __name__=='__main__':
    path=Path('ResearchVerification/Friedland/SquareH2')
    emit(Path('.'),[(path/f'SimplifiedSubmission{m}.lean').read_text() for m in ['SparseReplay1009','SparseJetUnits','AllJetUnits']])
