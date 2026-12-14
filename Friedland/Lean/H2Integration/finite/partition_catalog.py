"""Compare the 61 end statements and data with the fixed segmented drafts.
The interval analysis counts comparisons, not heartbeats or verified cases.
"""
import argparse,json,re
from pathlib import Path
from group_cases import ANCHOR,BASE,HERE,formats,hashed,grouped
from emit_rows import decode
from seed_sources import write
from split_closing import split_closing

def leaves(text,name,n,weight):
    pattern=r'^theorem '+name+r'From(\d+)Len(\d+) : [^\n]* := by\n'
    parts=[(int(s),int(k)) for s,k in re.findall(pattern,text,re.M)]
    end=0
    for s,k in parts:
        if s!=end or k<1 or k*weight>4096:raise ValueError((name,s,k,weight))
        end+=k
    if end!=n:raise ValueError((name,n,parts))
    return dict(leaves=len(parts),total=n*weight,maximum=max(k for s,k in parts)*weight)

def audit(src,out,project=None,numbers=None):
    if (project is None)!=(numbers is None):raise ValueError("Specify both project and numbers")
    cat=HERE.parent/'records/integration/square_groups/segmented_sources.json'
    base=json.loads(cat.read_bytes())
    t=json.loads((HERE/'templates61.json').read_bytes())
    result=dict(mode='comparison counts only',segmented=hashed(cat),generator=hashed(HERE/'split_closing.py'),
                limit=4096,anchor=ANCHOR,cases={})
    keys,tab=formats()
    if keys!=list(base['cases']):raise ValueError('Catalog order')
    out.mkdir(exist_ok=True,parents=True)
    for i,k in enumerate(keys):
        filename=(BASE if k==ANCHOR else 'SeedGroup'+str(i))+'.lean'
        file=src/filename
        if hashed(file)!=base['cases'][k]['source']:raise ValueError(k)
        old=file.read_text()
        if k==ANCHOR:
            result['cases'][k]=write(out,filename,old)
            continue
        c=decode(t[k])['case']
        a,n,r,u,h=[c[key] for key in ('a','templates','d','N','h')]
        if (tab[i][0],tab[i][5],tab[i][6],tab[i][3])!=(a,n,r,h):raise ValueError('Bad dimensions')
        if 'import FinIntervals\n' not in old:raise ValueError('Missing intervals')
        new=split_closing(old,c).removeprefix('import FinIntervals\n')
        if new.split('def matchPivotRow ')[0]!=old.split('theorem complete :')[0]:
            raise ValueError('Input tables changed')
        if new.split('  · intro t i\n')[-1]!=old.split('  · intro t i\n')[-1]:
            raise ValueError('Changed conclusion')
        if new.count(f'theorem verified_{k} : compactCheck {i} :=')!=1:raise ValueError(k)
        if project and new!=grouped(project,numbers,[k],partition=True):
            raise ValueError('Different project source '+k)
        rec=write(out,filename,new)
        rec['pivot']=leaves(new,'matchPivot',r,n*(a*h*h-u))
        template='def matchTemplateRow ' in new
        rec['by_template']=template
        rec['residual']=leaves(new,'matchTemplate',n,r*u) if template else leaves(new,'matchResidual',r,n*u)
        if rec['pivot']['total']+rec['residual']['total']!=n*r*a*h*h:raise ValueError(k)
        result['cases'][k]=rec
    for key,op in [('maximum',max),('total',sum),('leaves',sum)]:
        result[key]=op(v[field][key] for k,v in result['cases'].items() if k!=ANCHOR for field in ['pivot','residual'])
    print('Cases',len(keys),'maximum',result['maximum'],'total',result['total'],'leaves',result['leaves'])
    print('Templates',[k for k,v in result['cases'].items() if v.get('by_template')])
    write(out,'partition_sources.json',json.dumps(result,indent=2)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('segmented','out'):p.add_argument(name,type=Path)
    p.add_argument('--project',type=Path)
    p.add_argument('--numbers',type=Path)
    a=p.parse_args()
    audit(a.segmented,a.out,a.project,a.numbers)
