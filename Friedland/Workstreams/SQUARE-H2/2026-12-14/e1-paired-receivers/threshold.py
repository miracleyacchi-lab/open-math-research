# Condensed exact threshold reproducer; no rank-certificate hypotheses.
def cd(n,d): return -(-n//d)
def good(a,k):
    h=(a-1)//2
    return (a-2*k)**2*(h*h-k)>=2*k*k*(h-1)
def cap(a):
    lo=a//3; hi=(a-1)//2
    while lo<hi:
        m=(lo+hi+1)//2
        if good(a,m):lo=m
        else:hi=m-1
    return lo
def start(a,k):
    h=(a-1)//2; d=4*k-a
    m=max(a,cd(a*(a-2)**2-d*(a-2),2*d))
    return m+(m-h)%2
if __name__=='__main__':
    for a in (9,11,13,15,17,19,21,23,25,27,29,31,51,101,201,1001):
        print(a,cap(a),start(a,a//3),start(a,cap(a)))
