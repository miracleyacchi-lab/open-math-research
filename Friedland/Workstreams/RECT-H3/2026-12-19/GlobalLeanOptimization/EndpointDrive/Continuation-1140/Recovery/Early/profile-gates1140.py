"""Exact pinned local source/known-header inventory of the four Early/Third gates.
This is not a P38 acceptance check or a timing forecast.
"""
import subprocess,sys
from pathlib import Path
q=Path(__file__).resolve().parent
gates=['EarlyThirdGridFromQuotas100','EarlyThirdGroupBalance100',
       'ThirdGridReceiptBridgeNext','ThirdOfficialAfterRestored387Ends']
print('gate\tcanonical_source_rebuild_candidates\tmissing_source_names\tfirst_ready_candidate\tlast_consumer')
for g in gates:
    rr=[s.split('\t') for s in subprocess.check_output([sys.executable,str(q/'early_dag1140.py'),g],text=True).splitlines()]
    pending=[r[1] for r in rr if r[0]=='ORDERED']
    missing=[r[1] for r in rr if r[0]=='MISSING']
    print(g,len(pending),','.join(missing),pending[0] if pending else '',pending[-1] if pending else '',sep='\t')
