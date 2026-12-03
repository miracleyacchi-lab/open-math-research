from itertools import permutations

def ceildiv(x,y):return -(-x//y)
def F(a,b,r,mu,nu):
    u=max(a-mu,0);v=max(b-mu,0)
    return max(0,u*v-min(nu,u)*min(nu,v)-(r-mu-nu))
def bound(a,b,c,r):
    m,t=divmod(r,c);L=c-t;K=min(t,L)
    return (L-K)*F(a,b,r,m,m)+(t-K)*F(a,b,r,m+1,m+1)+K*(F(a,b,r,m,m+1)+F(a,b,r,m+1,m)) if t else c*F(a,b,r,m,m)
def best(a,b,c,r):return min(bound(x,y,z,r) for x,y,z in {(a,b,c),(a,c,b),(b,c,a)})
def old_disjoint(a,b,c,r):
    d=a*b-r;s=a+b-2
    if d<s: return False
    w=min(a,b,a*s//d,b*s//d,c)
    if w<2:return False
    dp=[r+1]*(c+1);dp[0]=0
    for k in range(2,c+1):
        dp[k]=min((dp[k-n]+ceildiv(n*d,s) for n in range(2,min(k,w)+1)),default=r+1)
    return dp[c]<=r
if __name__=='__main__':
    count=full=div=nondiv=outside=0;examples=[];nondivex=[];bestgap=0;perfect_obstruction=0
    for a in range(4,21):
      for b in range(a,41):
       for c in range(b,min(100,(a-1)*(b-1))+1):
        r=ceildiv(a*b*c,a+b+c-2);count+=1
        if r%c==0:
            div+=1;assert bound(a,b,c,r)==0
        if best(a,b,c,r)==0:
            full+=1
            if all(r%x for x in (a,b,c)):
                nondiv+=1
                if len(nondivex)<20:nondivex.append((a,b,c,r))
            if not any(old_disjoint(x,y,z,r) for x,y,z in {(a,b,c),(a,c,b),(b,c,a)}):
                outside+=1
                if len(examples)<30:examples.append((a,b,c,r, [bound(x,y,z,r) for x,y,z in [(a,b,c),(a,c,b),(b,c,a)]]))
        # Upper bound from rounded uniform construction, irrespective of local rank theorems
        R=c*ceildiv(a*b,a+b+c-2)
        assert R>=r and bound(a,b,c,R)==0
        if r*(a+b+c-2)==a*b*c and r%c and 2*(r//c+1)<=a:
            assert bound(a,b,c,r)>0
            perfect_obstruction+=1
    print('TRIPLES',count,'CYCLIC_CERTIFIES',full,'DIVISIBLE_LARGEST',div,'NONE_OF_AXES_DIVIDES_AND_CERTIFIES',nondiv,'OUTSIDE_F034_DISJOINT',outside)
    print('FIRST_OUTSIDE',examples);print('FIRST_NONDIVISIBLE',nondivex);print('PERFECT_BALANCED_NONINTEGRAL_OBSTRUCTION',perfect_obstruction)
