"""Place all declarations for one case behind a single import of PanelSound.
The arithmetic modules are reused as inputs. This research build does not
import any extracted-definition fixtures and is separate from official lint.
"""
from pathlib import Path
import argparse,csv,json
from emit_rows import HERE,decode,sha
from panel_source import source
from weight_source import render
from closing_source import build
from finish_square import formats,check_table

def bundle(d,k,numeric,walk=False,segmented=False,partition=False):
    keys,tab=formats()
    check_table(d,tab)
    i=keys.index(k)
    t,c,inv=(json.loads(p.read_bytes()) for p in [HERE/'templates61.json',HERE/'core61.json',HERE.parent/'records/integration/inverses61.json'])
    rec=decode(t[k])
    core=decode(c[k])
    prior=inv['results'][k]
    projs=['WeightProof','SeedRecord','SeedClosing']
    def proj(m):
        s=d/(m+'.lean')
        return s.read_text()
    pieces=[(m,proj(m)) for m in projs]
    panels=list(source(k,rec,prior))
    weights=render(k,rec,core,prior)
    if segmented or partition:
        from panel_segments import segments
        from fin_intervals import split_weights
        panels=[(name,segments(text,rec['case'],j)) for j,(name,text) in enumerate(panels)]
        weights=split_weights(weights,rec['case'],32)
    elif walk:
        from panel_walk import transform
        panels=[(name,transform(text,rec['case'],i)) for i,(name,text) in enumerate(panels)]
    pieces+=panels
    closing=build(k,rec,core,numeric)
    if partition:
        from split_closing import split_closing
        closing=split_closing(closing,rec['case'])
    pieces+=[('Weight'+k,weights),('Close'+k,closing)]
    inside={m for m,_ in pieces}
    out='';deps=[]
    for m,s in pieces:
        body=[]
        for line in s.splitlines():
            if not line.startswith('import '):body.append(line);continue
            name=line.split()[1]
            if name not in inside and name not in deps:deps.append(name)
        out+='\nsection\n'+'\n'.join(body).strip()+'\nend\n'
    out+=f'''
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark

theorem verified_{k} : compactCheck {i} :=
  record_closes (a:={tab[i][0]}) (q:={tab[i][2]}) (h:={tab[i][3]}) (k:={tab[i][4]})
    (n:={tab[i][5]}) (u:={rec['case']['N']}) (r:={tab[i][6]}) {tab[i][7]}
    (by decide) (by decide) (by decide) Close{k}.complete
#print axioms verified_{k}
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
'''
    return ''.join('import '+m+'\n' for m in deps)+out

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    p.add_argument('numeric',type=Path)
    p.add_argument('key')
    a=p.parse_args()
    raw=bundle(a.work,a.key,a.numeric)
    dest=a.work/('Bundle'+a.key+'.lean')
    if dest.with_suffix('.olean').exists() and dest.read_text()!=raw:raise FileExistsError(dest)
    dest.write_text(raw)
    print(dest.name,sha(raw.encode()),len(raw.encode()))
