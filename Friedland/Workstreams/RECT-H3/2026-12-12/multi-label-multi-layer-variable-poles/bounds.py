"""New certified recursion terms. R[j] is old rank lower bound after j participating labels removed, all radial pairs retained."""
def multi_same(n,ell,t,h,delta0,R,j):
    spare=ell*(t+h)-n*h
    assert 1<=j<=ell<n and spare>=0
    return n*h+min(R[0]+min(j*t,spare),j*delta0+R[j])
def multi_layers(n,ell,hs,caps,delta0,R):
    caps=sorted(caps,reverse=True)
    assert len(caps)<=n and all(a>=0 for a in caps)
    tail=sum(caps);bound=R[0]+tail
    for j,a in enumerate(caps,1):
        tail-=a
        bound=min(bound,j*delta0+R[j]+tail)
    return n*sum(hs)+bound
def variable_poles(d,n,ell,h,p,delta0,delta_p,R,Rp):
    spare=ell*(h+1)-n*h
    assert 0<=h<=d-2 and 1<=p<=d-2-h and spare>=0
    return n*h+min(R+min(ell,spare,d-1-h-p),n*(delta0-delta_p)+Rp)

