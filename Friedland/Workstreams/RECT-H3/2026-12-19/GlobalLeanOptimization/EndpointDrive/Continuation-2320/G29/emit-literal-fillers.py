from pathlib import Path
from collections import Counter
p=Path(__file__).parent
q=p.parent.parent/'h3-publish-2258/G29/emit-allocation.py'
s=q.read_text().split('fmt=',1)[0]
args={'__file__':str(q)}
exec(s,args)
M,d,ell,groups=(args[x] for x in ('M','d','ell','groups'))
K=[47-x for x in M]
for g in range(25):
    rights={}
    costs=Counter()
    for i in range(25):
        for r,o,coords in groups[i]:
            if r==g:
                for j,v in enumerate(coords):
                    assert (i,j+o) not in rights
                    rights[i,j+o]=v
                    costs[v]+=1+d[i]
    outside=[(i,j) for i in range(25) if i!=g and (i+1)%25!=g for j in range(M[i]) if (i,j) not in rights]
    missing=[v for v in range(ell[g]) for _ in range(K[g]-costs[v])]
    assert len(missing)<=len(outside) and max(costs.values())<=K[g]
    f=[(v,i,j) for v,(i,j) in zip(missing,outside)]
    assert len(f)==len(missing)
    out='import G29OneTargetFastPlacement\n\nnamespace RectangularH3.G29OneTarget\n'
    out+=f'def fillerLiteral{g} : List (Nat × Nat × Nat) := [\n'
    for i in range(0,len(f),20):
        out+='  '+', '.join(f'({v},{i},{j})' for v,i,j in f[i:i+20])+(',\n' if i+20<len(f) else '\n')
    out+=f']\ntheorem filler_literal_ok_{g} : literalFillOK {g} fillerLiteral{g} = true := by decide +kernel\n'
    out+=f'#print axioms filler_literal_ok_{g}\nend RectangularH3.G29OneTarget\n'
    (p/'Source'/f'G29OneTargetLiteralFill{g}.lean').write_text(out)
