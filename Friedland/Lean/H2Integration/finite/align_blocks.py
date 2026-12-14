"""Regenerate typed positions in the literal marked tangent for the existing numeric pages."""
from pathlib import Path
import argparse,json
from emit_rows import HERE,decode,sha

def rtext(j,a,h):
    t,s=divmod(j,a+2*h)
    if s<a:y=f'.inl {s}'
    elif s<a+h:y=f'.inr (.inl {s-a})'
    else:y=f'.inr (.inr {s-a-h})'
    return f'({t},{y})'

def ctext(j,h):
    i,u=divmod(j,h*h)
    y,z=divmod(u,h)
    return f'({i},{y},{z})'

def generate(work,base,t,c):
    src=(work/(base+'.lean')).read_text()
    header=(f'import MarkCell\nimport {base}\n'
            'namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark\n'
            'open Friedland.Word.Numeric\nset_option maxHeartbeats 5000000\n'
            'set_option maxRecDepth 7500\n')
    out=[header]
    rows=0;blocks=0
    for key,part,n,_,_ in json.loads((work/(('Units8' if base.startswith('Units') else 'OtherBlocks')+'.json')).read_text())[base]['units']:
        if not part.startswith('d'):continue
        m=decode(t[key])['case'];core=decode(c[key])
        a,h,k,seed=[m[z] for z in ('a','h','k','seed')]
        i=int(part[1:]);offset=sum(core['sizes'][:i])
        name='c'+key+'_'+part
        assert core['sizes'][i]==n>0 and ('def '+name+'A ') in src
        r=core['top'][offset:offset+n];v=core['cols'][offset:offset+n]
        assert all(0<=j<k*(a+2*h) for j in r) and all(j//(h*h)==i for j in v)
        rr=','.join(rtext(j,a,h) for j in r)
        cc=','.join(ctext(j,h) for j in v)
        out.extend([f'def {name}R (i:Fin {n}) : Eqn {a} {h} {k} := (#[{rr}] : Array (Eqn {a} {h} {k}))[i.val]?.getD (0,.inl 0)\n',
                    f'def {name}C (i:Fin {n}) : Slot {a} {h} := (#[{cc}] : Array (Slot {a} {h}))[i.val]?.getD (0,0,0)\n',
                    f'theorem {name}matches : agree {seed} {name}R {name}C {name}A := by decide +kernel\n',
                    f'#print axioms {name}matches\n'])
        rows+=n*n;blocks+=1
    if not blocks:return
    out.append('end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark\n')
    dest=work/('Align'+base+'.lean')
    dest.write_text(''.join(out))
    return [blocks,rows,sha(dest.read_bytes()),sha(src.encode())]

def main():
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path)
    a=p.parse_args()
    t,c=(json.loads((HERE/f).read_text()) for f in ('templates61.json','core61.json'))
    found={}
    for g in ('Units8','OtherBlocks'):
        for base,m in json.loads((a.work/(g+'.json')).read_text()).items():
            assert m['source_sha256']==sha((a.work/(base+'.lean')).read_bytes())
            data=generate(a.work,base,t,c)
            if data:found['Align'+base]=data
    assert sum(v[0] for v in found.values())==851
    (a.work/'Align.json').write_text(json.dumps(found,indent=2)+'\n')
    print(*found)
if __name__=='__main__':main()
