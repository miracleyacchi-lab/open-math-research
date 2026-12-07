"""Fixed diagonal remainder and ordinary cross templates for 4<=t<=b."""
from verify import context,put,prefixes,cross

def joint(h,i,j,p,seed):
    b,c=h+i,h+j;N=4*b*c;B={}
    vec,prod,A,Y,Z=context(b,c,p,seed)
    for l in range(h):
        x=vec(4);y,z=Y[l],Z[l]
        for a in A:put(B,prod(a,y,z),p)
        for w in Y:put(B,prod(x,w,z),p)
        for w in Z:put(B,prod(x,y,w),p)
    D=N-h*(b+c+2)
    return prefixes(B,N,D,p,vec,prod,A,b,c)

def main():
    cases=[(h,i,j) for h in range(4,8) for i in range(4) for j in range(i,4)]
    n=retry_count=0
    for p in (101,1009):
        for i,args in enumerate(cases):
            for retry in range(20):
                seed=51728+1000*i+retry;err=joint(*args,p,seed)
                if err is None:print('PASS',args,p,seed,flush=True);n+=1;break
                print('RETRY',args,p,seed,err,flush=True);retry_count+=1
            else:raise RuntimeError((args,p,err))
    print('SUCCESS',n,'of',2*len(cases),'retries',retry_count,flush=True)
if __name__=='__main__':main()
