from math import gcd,lcm
from collections import Counter
from prior import params,layout,feasible,cd

def opt_layouts(a,b,d,r,D,L,e,u,q,k):
    f=r-k*L
    if f<=0:return []
    if L+1>b:return []
    qmax=min(q,(b-L-1)//L) if L*u>=e else 0
    terms=[(u*i,min(L,(D-(d+u)*i)//d)) for i in range(L+1) if (d+u)*i<D]
    out=[]
    for Q in range(qmax+1):
        h=d-e-Q*e;w=k-f*(Q+1);v=min(w,(b-L-1)//L-Q)
        if w<0 or w*e<f*h:raise AssertionError
        if h==0: B=()
        else:B=tuple(min(x+j*y for x,y in terms) for j in range(1,h+1))
        out.append((Q,h,f,w,v,w*e-f*h,B))
    return out

def ok(e,lay,delta):
    Q,h,f,w,v,slack,B=lay
    if not delta:return True
    if not h or not w or delta>f*h:return False
    p=cd(delta,f);ell=cd(slack+delta,w)
    if ell>e:return False
    return all(j*(h-p)>=v*max(0,ell+B[j-1]-e) for j in range(1,p+1))

def main():
    cnt=Counter(); examples=[];perfect=[];small=[];outside=[]
    for a in range(4,31):
        for b in range(a,101):
            for d in range(2,b-1):
                z=params(a,b,d)
                if z is None:continue
                S,D,r,L,e,u,q,h,B1,B=z
                lo=max(b,(r-1)*S//(D+1)+1);hi=min((a-1)*(b-1),r*S//D)
                for c in range(lo,hi+1):
                    k=r-c;f=r-k*L;G=lcm(gcd(r,a),gcd(r,b),gcd(r,c))
                    lay=layout(z,b,r,k,True);prev=lay is not None and not feasible(z,lay,G)
                    cnt['previous']+=prev
                    opts=opt_layouts(a,b,d,r,D,L,e,u,q,k)
                    if f<=0: new=True;good=None
                    else: good=next((x for x in opts if not ok(e,x,G)),None);new=good is not None
                    cnt['new']+=new;cnt['eligible']+=bool(lay is not None or opts or f<=0)
                    if new and not prev:
                        cnt['extra']+=1;cnt['perfect']+=int(r*S==c*D);cnt['outside old layout']+=int(lay is None)
                        row=(a,b,c,r,d,L,e,u,q,h,B1,G,good[:6])
                        if len(examples)<20:examples.append(row)
                        if r*S==c*D and len(perfect)<20:perfect.append(row)
                        if r*d<=1000 and len(small)<30:small.append(row)
                        if lay is None and len(outside)<20:outside.append(row)
    print(dict(cnt)); print('examples',examples);print('perfect',perfect);print('small',small);print('outside',outside)
if __name__=='__main__':main()
