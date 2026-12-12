# New recursion terms, to be combined with the prior certified lower bounds.
def layer_bound(n,ell,t,h,R0):
    return R0+min(n*h,ell*(t+h))
def repaired_layer_bound(n,ell,t,h,delta0,R0,Rminus):
    assert n>ell and ell*(t+h)>n*h
    return n*h+min(R0+min(t,ell*(t+h)-n*h),delta0+Rminus)
def admissible(d,c,m,n,delta,t,h,repair=False):
    cap=d-3 if repair else (d-1 if t==1 else d-2)
    return 1<=t<=c-2 and 0<=h<=min(cap,delta) and m-(d-1)*t+h>=n

