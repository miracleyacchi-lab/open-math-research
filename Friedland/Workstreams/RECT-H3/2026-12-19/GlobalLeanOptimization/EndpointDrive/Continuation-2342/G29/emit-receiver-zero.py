from pathlib import Path
import re,json
p=Path(__file__).parent
q=p.parent.parent/'h3-publish-2258/G29/emit-allocation.py'
s=q.read_text().split('fmt=',1)[0]
a={'__file__':str(q)}; exec(s,a)
M,d,ell,groups=(a[x] for x in ('M','d','ell','groups'))
offset=lambda i:608//25*i+i*(608%25)//25
src=p.parent.parent/'h3-publish-2320/G29/Source/G29OneTargetLiteralFill0.lean'
fill=[tuple(map(int,t)) for t in re.findall(r'\((\d+),(\d+),(\d+)\)',src.read_text())]
O=[(24-s)%25 for s in range(24)]; before=[0]*ell[0]; table=[]
for i in O:
    placed=[]
    group=[(start,coords) for dest,start,coords in groups[i] if dest==0]
    assert len(group)<=1
    for v in range(ell[0]):
        f=[j for t,k,j in fill if t==v and k==i]
        U=[start+coords.index(v) for start,coords in group if v in coords]
        assert len(U)<=1 and len(f)==len(set(f))
        S=[] if not U else [j for start,coords in group for j in range(start,start+len(coords)) if j!=U[0]]
        assert not(set(f)&(set(S)|set(U)))
        m=len(f)+(1+d[i] if U else 0)
        assert before[v]+m<=47-M[0]
        placed.append({'coord':v,'before':before[v],'added':m,'after':before[v]+m,
          'filler' : f,'filler608':[offset(i)+j for j in f], 'reserve':U,
          'reserve608':[offset(i)+j for j in U], 'kernelRetained':S,
          'kernelCols':d[i] if U else 0, 'fullSparkComplement':M[i]-len(S) if U else None})
        before[v]+=m
    table.append({'donor':i,'adjacentDonor':(i+1)%25,'perCoordinate':placed})
assert before==[47-M[0]]*ell[0]
(p/'RECEIVER0-REPLAY.json').write_text(json.dumps({'receiver':0,'status':'outside computation, not a Lean rank or coefficient receipt','K':47-M[0], 'ell':ell[0], 'stages':table},indent=2)+'\n')
print('receiver 0, processed',len(O),'donor stages, each of',ell[0],'coordinates receives',47-M[0],'columns: output arithmetic only')
