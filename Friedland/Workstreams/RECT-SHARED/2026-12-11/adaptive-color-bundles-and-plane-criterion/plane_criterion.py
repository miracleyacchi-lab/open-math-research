"""Pure-plane criterion, arithmetic-only; proved in PROOF.md."""
def criterion(a,b,c):
    assert a%2==0 and 4<=a<=b<c<(a-1)*(b-1)
    g=a//2;L=b+c-2
    r=(a*b*c+a+L-1)//(a+L)
    n,t=divmod(r,g);sig=r*(a+L)-a*b*c
    defect=max(0,2*b*c-n*L-2*r+n*max(0,n-b))
    assert 2<=n<=2*b-2 and n<c
    assert (defect==0)==(sig>=t*L+g*n*max(0,n-b))
    if sig==0:assert (defect==0)==(t==0 and c<=a+b-2)
    return r,n,t,sig,defect
if __name__=='__main__':
    count=good=perfect=passperfect=0
    for a in range(4,42,2):
        for b in range(a,61):
            for c in range(b+1,min((a-1)*(b-1),3*b+1)):
                r,n,t,sig,D=criterion(a,b,c);count+=1;good+=D==0
                perfect+=sig==0;passperfect+=(sig==0 and D==0)
    print(count,good,perfect,passperfect)
