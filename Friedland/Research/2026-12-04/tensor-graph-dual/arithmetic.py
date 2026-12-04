"""Perfect-budget obstruction for arbitrary degree distributions; integer audit."""
from collections import Counter

def x(b,c,r,d):return b*c-r-d*(b+c-2)+d*(d-1)
def allowed(b,c,r):return [d for d in range(min(b,c)+1) if x(b,c,r,d)>=0 and x(b,c,r,d)%2==0]
def feasible(a,b,c,r):
    A=allowed(b,c,r)
    if not A:return False
    step=2 if (b+c-2)%2 else 1
    assert A==list(range(A[0],A[-1]+1,step))
    return a*A[0]<=r<=a*A[-1] and (r-a*A[0])%step==0

def scan():
    count=Counter(); examples=[]
    for a in range(5,41):
        for b in range(a,61):
            for c in range(b,(a-1)*(b-1)+1):
                h=a+b+c-2;n=a*b*c
                if n%h:continue
                r=n//h
                count['perfect']+=1
                # r>max ensures row degree cap proof applies without exceptional full rows.
                if r<=c:continue
                count['perfect_r_gt_max']+=1
                ok=[feasible(i,j,k,r) for i,j,k in ((a,b,c),(b,a,c),(c,a,b))]
                allpar=all((j+k-2)%2==0 and (j*k-r)%2==1 for i,j,k in ((a,b,c),(b,a,c),(c,a,b)))
                if not any(ok):
                    count['all_orientation_obstruction']+=1
                    count['all_parity_only']+=allpar
                    count['not_all_parity_only']+=not allpar
                    if not allpar and len(examples)<8:examples.append((a,b,c,r))
    print('perfect_scan',dict(count),'examples',examples,flush=True)

def small_dp():
    ct=0
    for a in range(2,8):
        for b in range(2,10):
            for c in range(2,11):
                for r in range(1,a*b+1):
                    A=allowed(b,c,r); v={0}
                    for _ in range(a):v={i+d for i in v for d in A}
                    assert (r in v)==feasible(a,b,c,r)
                    ct+=1
    print('degree_sum_dp',ct,flush=True)

def family():
    ct=0
    for n in range(2,102):
        for t in range(5,105,2):
            a=4*n;b=(2*n-1)*t;c=(a-3)*b-(a-2);r=2*n*((a-3)*t-2)
            assert a<=b<=c<=(a-1)*(b-1) and r>c
            assert r*(a+b+c-2)==a*b*c
            assert a%2==0 and b%2==1 and c%2==1 and r%2==0
            assert r>(a-2)*b and r<a*b
            assert c<r<2*c
            assert x(a,c,r,a)==a-r<0
            assert x(a,b,r,2)<0
            assert (r-c)*(2*n-2)==2*c-r
            delta=(a-1)*(b-1)-(r-1)
            assert delta==t+2
            x2=(a-2)*(b-2)-(r-2)
            assert x2<0 and 2-x2==(2*n-2)*delta
            assert a>=2*n+1 and r>=3
            assert not any(feasible(i,j,k,r) for i,j,k in ((a,b,c),(b,a,c),(c,a,b)))
            ct+=1
    print('all_axis_obstruction_family_arithmetic',ct,flush=True)
if __name__=='__main__':small_dp();family();scan()
