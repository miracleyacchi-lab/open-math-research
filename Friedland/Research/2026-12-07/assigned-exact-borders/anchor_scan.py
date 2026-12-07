"""Integer arithmetic audit of the assigned square parent; only proved borders.
Counts are remaining seed obligations of these specific inductions, not solved fractions.
"""
from math import isqrt
from collections import Counter
from width_one import expected as R,ceildiv,rmin
from reduced_border_strong import bound


def first(a,eps,k):
    # ceil(eta/4 + C/[4(2m+a-2)]) <= k
    C=a*(a-2)**2;eta=(2*a*eps-a*(a-2))%4;j=4*k-eta
    assert j>0
    m=max(a,ceildiv(C-j*(a-2),2*j))
    return m+(eps-m)%2

def anchors(a):
    out=set()
    for eps in (0,1):
        b=a+(eps-a)%2;eta=(2*a*eps-a*(a-2))%4
        C=a*(a-2)**2
        K=ceildiv(eta*(2*b+a-2)+C,4*(2*b+a-2))
        out.update(first(a,eps,k) for k in range(1,K+1))
    return sorted(out)

def anchors_brute(a):
    ans=[]
    for eps in (0,1):
        b=a+(eps-a)%2;end=first(a,eps,1)
        ans.extend(m for m in range(b,end+1,2) if m==b or R(a,m)<R(a,m-2)+a)
    return sorted(ans)

def simple(a,m,l):return ceildiv(l*(2*m-l+2),4)+(a-l)*(m-l//4+1)

def incoming(a,m,mode):
    if m>=a+1:
        b=m-1;l=R(a,m)-R(a,b)
        if 1<=l<=a and R(a,b)>=rmin(a,b,l):return 1
    if m>=a+2:
        b=m-2;l=R(a,m)-R(a,b)
        if l==a:return 2
        if l>=4 and R(a,b)>=(simple(a,b,l) if mode==0 else bound(a,b,l)):return 2
    return 0

def main():
    assert anchors(7)==[7,8,9,10,15,28,85]
    assert anchors(8)==[8,9,10,15,16,33,34]
    for a in range(4,41):assert anchors(a)==anchors_brute(a)
    totals=Counter();rows=[];extra=[];perfect_obstacle=[]
    for a in range(9,101):
        aa=anchors(a);S=set(aa);new=[];basic=[];impossible=0;extra_rounding=0;one=0
        for m in aa:
            if incoming(a,m,0):basic.append(m)
            if incoming(a,m,1):new.append(m)
            if incoming(a,m,1)==1:one+=1
            if m>=a+2:
                b=m-2;l=R(a,m)-R(a,b)
                if 4*R(a,b)+l*(a+2*b+2)<a*(4*b+4):
                    impossible+=1
                    assert m not in new or incoming(a,m,1)==1
                    if len(perfect_obstacle)<10:perfect_obstacle.append((a,b,m,l))
                elif l>=4 and m not in new:extra_rounding+=1
            if m in new and m not in basic and len(extra)<15:
                b=m-2;l=R(a,m)-R(a,b);extra.append((a,b,m,l,R(a,b),simple(a,b,l),bound(a,b,l)))
        # a valid universal O(a^1.5) bound for the old anchor set:
        T=isqrt(a**3)+1;assert len(aa)<=T+2+2*ceildiv(a*(a-2)**2,4*(2*T+a-2))+2
        totals['prior_anchors']+=len(aa);totals['simple_removed']+=len(basic);totals['strong_removed']+=len(new);totals['remaining']+=len(aa)-len(new);totals['dimension_obstruction']+=impossible;totals['rounding_gap']+=extra_rounding;totals['width_one_removed']+=one
        if a in [9,10,11,12,13,14,15,16,20,30,50,100]:rows.append((a,len(aa),len(basic),len(new),len(aa)-len(new),impossible,extra_rounding))
    for a in range(7,2002,2):
        s=a//2;d=a-2;g=(a*d-1)//2;M=d*g
        assert M==first(a,1,1) and R(a,M)==g*g
        l=R(a,M+1)-R(a,M);assert l==s+1 and R(a,M)>=rmin(a,M,l)
        for t in (0,1,10,1000,1000000):
            assert R(a,M+2*t)==g*g+a*t
            assert R(a,M+1+2*t)==g*g+s+1+a*t
    # Check the all-even padded width-one obstruction at varying m.
    for a in range(6,2001,2):
        s=a//2
        for m in (a,a+1,a*a,first(a,0,1),first(a,1,1),a**3+1):
            l=R(a,m+1)-R(a,m);assert 1<=l<=s
            assert R(a,m)<rmin(a,m,l)
    print('ANCHOR_INVERSE_BRUTE_MATCH_4_TO_40')
    print('TOTALS_A9_TO_100',dict(totals))
    print('ROWS (a,prior,simple_removed,strong_removed,remaining,dimension_obstruction,rounding_gap)',rows)
    print('EXTRA_STRONG_EXAMPLES (a,b,m,l,r,simple,strong)',extra)
    print('FIRST_DIMENSION_OBSTRUCTIONS',perfect_obstacle)
    print('ODD_TAIL_ARITHMETIC',998,'EVEN_OBSTRUCTION_ARITHMETIC',998*6)
if __name__=='__main__':main()
