"""Bounded diagnostic factor search; timeout is an unresolved case, never proof."""
import json,pathlib,multiprocessing,time,sys
import sympy as sp
D=pathlib.Path(__file__).resolve().parent
J=json.loads((D/'discovery.json').read_text())
LIMIT=int(sys.argv[1]) if len(sys.argv)>1 else 100000

def worker(n,q):
    try:
        fs=sp.factorint(n,limit=LIMIT)
        q.put({str(int(p)):int(v) for p,v in fs.items()})
    except Exception as exc: q.put({'error':type(exc).__name__})

saved=D/'refinement_diagnostics.json'
out={x['parent']:x for x in json.loads(saved.read_text())} if saved.exists() else {}
attempts=[]
for case in J['results']:
    if case['all_E']['terminal'] is not None: continue
    for ps in case['all_E']['roots']:
        n=int(ps)+1;queue=multiprocessing.Queue();proc=multiprocessing.Process(target=worker,args=(n,queue))
        proc.start();proc.join(25)
        if proc.is_alive(): proc.terminate();proc.join();fs={'status':'timeout'}
        else:
            try:fs=queue.get(timeout=1)
            except Exception:fs={'status':'no_result'}
        row={'r':case['r'],'parent':ps,'factors':fs}
        attempts.append(row)
        if all(q.isdecimal() for q in fs):out[ps]=row
        saved.write_text(json.dumps(list(out.values()),indent=2)+'\n')
        (D/f'refinement_attempts_{LIMIT}.json').write_text(json.dumps(attempts,indent=2)+'\n')
        print(case['r'],fs,flush=True)
