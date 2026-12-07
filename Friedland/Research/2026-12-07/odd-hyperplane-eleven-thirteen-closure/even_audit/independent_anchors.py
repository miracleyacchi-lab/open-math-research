from pathlib import Path
import json, hashlib

def ceildiv(n, d):
    return (n+d-1)//d

def rank(a, m):
    return ceildiv(a*m*m, a+2*m-2)

def tail(s):
    d=s-1
    return 2*d*d+d-(4 if d%2==0 else 2)

def scan(s):
    a=2*s
    return [m for m in range(a,tail(s)) if m<a+2 or rank(a,m)<rank(a,m-2)+a]

def jump(s, stop):
    # The exact constant-ceiling interval ending at n is used, not source scan logic.
    d=s-1; N=s*d*d; ans=[]
    for parity in (0,1):
        m=2*s+parity
        while m<stop:
            ans.append(m)
            n=m+d; k=ceildiv(N,n)
            if k==1: break
            last=(N-1)//(k-1)
            # Keep denominator parity equal to its starting parity, then take next width.
            last-= (last-n)%2
            assert last>=n
            m=last-d+2
    return sorted(ans)

summary=[]
for s in range(5,100):
    old=scan(s)
    new=jump(s,tail(s))
    assert old==new
    anchors_set=set(old)
    for m in range(2*s,tail(s)):
        k=ceildiv(s*(s-1)**2,m+s-1)
        assert rank(2*s,m)==s*(m-s+1)+k
        if m not in anchors_set:
            assert rank(2*s,m)==rank(2*s,m-2)+2*s
    summary.append({'s':s,'widths':tail(s)-2*s,'anchors':len(new),'last_width':tail(s)-1})
small={}
for a in (4,6,8):
    s=a//2; first=2*s
    stop=max(first+2,s*(s-1)**2-(s-1)+2)
    vals=jump(s,stop)
    small[str(a)]=[[m,rank(a,m)] for m in vals]
assert small['4']==[[4,7],[5,9]]
assert small['6']==[[6,14],[7,17],[10,25],[11,28]]
assert small['8']==[[8,24],[9,27],[10,31],[15,50],[16,54],[33,121],[34,125]]
res={'status':'pass','scope':'Exact arithmetic and canonical anchor coverage only; no geometric/Lean claim',
     'range_s_5_42':{k:sum(x[k] for x in summary if x['s']<=42) for k in ('widths','anchors')},
     'range_s_5_99':{k:sum(x[k] for x in summary) for k in ('widths','anchors')},
     'small_axis_anchors':small,'by_s':summary}
res['range_s_5_42']['propagated']=res['range_s_5_42']['widths']-res['range_s_5_42']['anchors']
res['range_s_5_99']['propagated']=res['range_s_5_99']['widths']-res['range_s_5_99']['anchors']
Path(__file__).with_name('independent_anchors.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps({k:v for k,v in res.items() if k!='by_s'},indent=2))
