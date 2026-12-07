from math import ceil

def cd(a,b): return (a+b-1)//b

def start(d,K,cap):
    s=d+1; N=s*d*d; m0=cd(N,K)-d
    hi=cd(N,K-1)-d-1
    b,R=divmod(d*d-K,2*K)
    # minimal feasible total width with balanced integer blocks under this cap
    low=max(s,cd(d*d-K-cap,2*K))
    # monotone piecewise-linear minimum residual for a fixed total width
    def residual(W):
        q,t=divmod(W,2*s)
        return (2*s-t)*max(0,d*d-K-2*K*q)+t*max(0,d*d-K-2*K*(q+1))
    lo=max(m0,d+2*s*low); high=d+2*s*max(low,b+1)
    high=max(high,lo)
    while lo<high:
        mid=(lo+high)//2
        if residual(mid-d)<=2*K*(d-1): high=mid
        else: lo=mid+1
    return lo if lo<=hi else None

def prev_B(d,K):
    s=d+1
    return d+(2*s-2)*max(s,cd(d*d-K,2*K))+max(s,cd(d*d-K*K,2*K))+max(s,cd((d-K)**2,2*K))

if __name__=='__main__':
    old_whole=new_whole=0; add=0; oldnew=0; first_new=0; checks=0; new_partial=0; ex=[]
    for d in range(4,100):
        s=d+1;N=s*d*d
        for K in range(2,d//2+1):
            m0=cd(N,K)-d; hi=cd(N,K-1)-d-1
            b,R=divmod(d*d-K,2*K);t=2*s*b-(m0-d)
            old=0<=t<=2*s and b-(t>0)>=s and R+2*K*(t>0)<=d-1
            now=start(d,K,2*d-3); old_bal=start(d,K,d-1)
            if now is not None:
                q,u=divmod(now-d,2*s);es=[max(0,d*d-K-2*K*q)]*(2*s-u)+[max(0,d*d-K-2*K*(q+1))]*u
                assert q>=s and max(es)<=2*d-3 and sum(es)<=2*K*(d-1)
                assert cd(N,now+d)==K and now>=m0
                if now==m0:new_whole+=1
                if now>m0:new_partial+=1
                if old:assert now==m0
                if not old and now==m0: first_new+=1
                # compare with union of previous B and whole-plateau test
                before=min(hi+1,max(m0,prev_B(d,K)),m0 if old else hi+1)
                add+=max(0,before-now)
                # compare with same optimized algorithm but smaller cap
                if old_bal is not None: assert old_bal>=now
                oldnew+=max(0,(hi+1 if old_bal is None else old_bal)-now)
                if not old and now==m0 and len(ex)<8:ex.append((d,K,m0,hi,t,R,max(es)))
            if old:old_whole+=1
            if t>=0:
                assert R<K and R+2*K*(t>0)<=2*d-3
            checks+=1
    print('plateaus',checks,'old whole',old_whole,'new whole',new_whole,'new first widths',first_new,'new partial',new_partial)
    print('extra widths over union of prior B and previous whole criterion',add)
    print('extra widths over optimized small-cap algorithm',oldnew)
    print('examples',ex)
    print('d15,K6',start(15,6,27),prev_B(15,6))
