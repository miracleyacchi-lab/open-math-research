def cd(x,y): return -(-x//y)
def component_sum(d,b,m,n):
    w=d*b-n
    assert w>=0
    return n*min(d+b-2,w)+(m-n)*min(b,w)
def loss_budget(d,a,b,c,m,n):
    return component_sum(d,b,m,n)-component_sum(a,b,m,n)-(d-a)*min(n,b*c)
def strata_gain(d,a,b,n,r):
    w=d*b-n;q=a*b-n;u=w-r
    assert 2<=a<=d and q>0 and 0<=r<=w
    loss=max([0]+[min(u,v*(d+b-v)-n)-(d-a)*v for v in range(1,min(a,b)+1)])
    return max(0,q-loss,q-(a*u)//d)
def lower(d,a,b,c,m,n,rho,proj=None):
    w=d*b-n;q=a*b-n
    assert q>0 and m>c and 0<=rho<=(m-c)*w
    if not rho:return 0
    r=cd(rho,m-c);beta=loss_budget(d,a,b,c,m,n)
    assert beta>=0
    gain=max(1,strata_gain(d,a,b,n,r),cd(max(0,rho-beta),m-c))
    if proj:gain=max([gain]+[cd(max(0,rho-beta-k),s) for s,k in proj])
    return min(rho,q,gain)
