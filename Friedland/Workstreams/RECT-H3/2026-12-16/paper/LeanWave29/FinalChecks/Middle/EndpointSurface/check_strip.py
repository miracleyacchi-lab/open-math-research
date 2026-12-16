"""Offline bookkeeping of the exact projected obligations; not a proof."""
from collections import Counter
def rank(a,b,c):
    return (a*b*c+a+b+c-3)//(a+b+c-2)
def pencils(a,b,c,r):
    s=min(a,r//(c//2))
    return c%2==0 and 3<=s and 2*a*b<=2*r+s*(a+b-2)
def fast(a,b,c,r):
    return (b*c<=r+(r//a)*(b+c-2) or
            a*c<=r+(r//b)*(a+c-2) or
            a*b<=r+min(r//c,a//2,b//2)*(a+b-2) or
            pencils(a,b,c,r) or pencils(a,c,b,r) or pencils(b,c,a,r))
def tally():
    vol=Counter();ends=Counter()
    for a in range(13,25):
        for b in range(a,65):
            L=a+b-2
            cap=(a-1)*(b-1)-1
            for c in range(b+1,cap+1):
                r=rank(a,b,c)
                d=a*b-r
                top=min(cap,r*L//d)
                assert c<=top and rank(a,b,top)==r
                key=c
                if c<=L+4:
                    tag='early-gate' if fast(a,b,c,r) else 'early-needed'
                elif c+6<=2*L:
                    tag='smallLower'
                elif 3*b<d:
                    tag='smallUpper34' if b<=34 else 'smallUpper35'
                else:
                    key=top
                    if d<=L+2: tag='through-two'
                    elif fast(a,b,top,r): tag='deficit-gate'
                    else: tag='deficit-needed'
                vol[tag]+=1
                if c==key: ends[tag]+=1
    print('strict formats',sum(vol.values()))
    for tag in sorted(vol):
        print(tag,vol[tag],('keys '+str(ends[tag])) if tag.endswith('needed') else '')
    print('short + deficit keys',ends['early-needed']+ends['deficit-needed'])
    print('covered by stated pieces and gates', sum(v for k,v in vol.items() if not k.endswith('needed')))
if __name__=='__main__':
    tally()
