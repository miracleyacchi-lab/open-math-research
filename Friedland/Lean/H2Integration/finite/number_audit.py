"""Verify direct numeric imports and their local receipts using the published source hashes.
Missing or interrupted jobs stay pending. No call to the elaborator is required.
"""
from pathlib import Path
from verify_panels import hashed,HERE
import argparse,json,re,sys,subprocess

def verify(ref,where,prior=None):
    nref=json.loads(ref.read_bytes())
    plan=ref.with_name('seed_sources.json')
    if nref['plan']!=hashed(plan):raise ValueError('Changed square assembly input')
    if set(nref['modules'])!=set(json.loads(plan.read_bytes())['imports'])-{'PanelSound'}:
        raise ValueError('Wrong set of imports')
    result={'sources':hashed(ref),'verified':{},'pending':[]}
    if prior and prior['sources']!=result['sources']:raise ValueError('Changed reference')
    for name,item in nref['modules'].items():
        f=where/(name+'.lean')
        ok=f.with_suffix('.ok')
        if not ok.exists():
            if prior and name in prior['verified']:raise ValueError('Previously checked receipt missing '+name)
            result['pending'].append(name)
            continue
        log,obj,kern=[f.with_suffix(ext) for ext in ('.log','.olean','.kernel')]
        data={'source':hashed(f),'olean':hashed(obj),'axioms':hashed(log),'replay':hashed(kern)}
        if data['source']!=item['source'] or f.stat().st_size!=item['bytes']:raise ValueError(name)
        if ok.read_text()!=''.join(data[k]+'  '+p.name+'\n' for k,p in [('source',f),('olean',obj),('axioms',log)]):
            raise ValueError('Changed files '+name)
        if prior and prior['verified'].get(name)==data:
            result['verified'][name]=data
            continue
        if '#print axioms ' not in f.read_text():raise ValueError('Missing audit '+name)
        subprocess.run([sys.executable,'-B',str(HERE.parent/'audit.py'),str(f),str(log)],
                       check=True,stdout=subprocess.DEVNULL)
        result['verified'][name]=data
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('numbers',type=Path)
    p.add_argument('reference',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--resume',action='store_true')
    a=p.parse_args()
    record=verify(a.reference,a.numbers,
        json.loads(a.out.read_bytes()) if a.resume and a.out.exists() else None)
    tmp=a.out.with_suffix('.tmp')
    tmp.write_text(json.dumps(record,indent=2)+'\n')
    tmp.replace(a.out)
    print(len(record['verified']),'verified direct numeric imports,',len(record['pending']),'pending')
