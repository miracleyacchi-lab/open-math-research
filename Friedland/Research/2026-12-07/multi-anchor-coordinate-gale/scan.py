from math import gcd

def local(a,b,p,n,k):
    M=p-2; q,s=divmod(a-p,M)
    # for a coordinate in or outside the n selected labels
    T=[(n,max(0,n-1-k),max(0,M*(n-1)-(M+1)*k)),(b-n,max(0,n-k),max(0,M*n-(M+1)*k))]
    E=sum(z*e for z,t,e in T)
    F=min(k*(q*j+max(0,j-(M-s)))+sum(z*min(e,(M-j)*t) for z,t,e in T) for j in range(M+1))
    return E-F

def global_cap(a,b,p,r,k):
    d=(p-2)*(b-1);D=a+b-2+d
    # all local rows from minimum budget to n (dominated if cost larger than rank sufficient)
    menu=[]
    for n in range(1,min(b,r)+1):
        lo=0;hi=n
        while lo<hi:
            j=(lo+hi)//2
            if local(a,b,p,n,j)==0:hi=j
            else:lo=j+1
        menu.append((n,lo))
    # min rows for exact r, unbounded knapsack
    dp=[0]+[r+1]*r
    for i in range(1,r+1):dp[i]=min(dp[i-n]+j for n,j in menu if n<=i)
    return dp[r]<=k,dp[r],menu

if __name__=='__main__':
    perfect=eligible=covered=0; examples=[]; failures=[]
    for a in range(5,26):
      for b in range(a,101):
       for p in range(3,a+1):
        d=(p-2)*(b-1);S=a+b-2;D=S+d;r=a*b-D
        if r<=0:continue
        # c in sorted critical range with expected r
        hi=min((r*S)//D,(a-1)*(b-1));lo=max(b,((r-1)*S)//(D+1)+1)
        if lo>hi:continue
        eligible+=hi-lo+1
        g=gcd(D,d);n=D//g;k=d//g
        if n<=b and local(a,b,p,n,k)==0:
            # repeat period, monotonic ceil row budget for final prefix by dimension-independent full proof? use direct local test remainder
            z=r%n; k2=(z*d+D-1)//D
            if not z or local(a,b,p,z,k2)==0:
                covered+=hi-lo+1
                if p>=4 and len(examples)<12:examples.append((a,b,hi,r,p,n,k))
        if r*S%D==0:
            perfect+=1
            if not(n<=b and local(a,b,p,n,k)==0):failures.append((a,b,hi,r,p,n,k))
    print('eligible formats',eligible,'period covered',covered,'perfect',perfect,'perfect period failures',len(failures));print('examples',examples);print('failures first',failures[:15])
    count=passn=perfect2=perfectpass=0; ex=[]
    for a in range(5,13):
      for b in range(a,31):
       for p in range(3,a+1):
        d=(p-2)*(b-1);S=a+b-2;D=S+d;r=a*b-D
        if r<=0:continue
        hi=min(r*S//D,(a-1)*(b-1));lo=max(b,(r-1)*S//(D+1)+1)
        if lo>hi:continue
        ok,cost,menu=global_cap(a,b,p,r,r-hi)
        count+=hi-lo+1;passn+=max(0,min(hi,r-cost)-lo+1)
        if r*S%D==0:perfect2+=1;perfectpass+=int(ok)
        if ok and p>=4 and len(ex)<12:ex.append((a,b,hi,r,p,cost))
    print('small DP formats',count,'covered',passn,'perfect',perfect2,'perfect covered',perfectpass,'examples',ex)
