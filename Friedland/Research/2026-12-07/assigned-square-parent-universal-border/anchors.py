"""Exact arithmetic for the width-two seed reduction (no finite width bound assumed)."""
from math import ceil

def cd(x,y):return -(-x//y)
def R(a,m):return cd(a*m*m,a+2*m-2)
def tail(a,eps):
    C=a*(a-2)**2
    eta=(2*a*eps-a*(a-2))%4
    j=4-eta
    m=max(a,cd(C-j*(a-2),2*j))
    return m+(eps-m)%2

def anchors(a):
    out=[]
    for eps in (0,1):
        start=a+(eps-a)%2;end=tail(a,eps)
        for m in range(start,end+1,2):
            if m==start or R(a,m)<R(a,m-2)+a:out.append(m)
    return sorted(out)

def main():
    assert anchors(7)==[7,8,9,10,15,28,85]
    assert anchors(8)==[8,9,10,15,16,33,34]
    checks=0
    for a in range(4,101):
        for eps in (0,1):
            b=a+(eps-a)%2;end=tail(a,eps)
            for m in range(b,end+1,2):
                if m>b:assert R(a,m)<=R(a,m-2)+a
                assert 4*R(a,m)>=a*(2*m-a+2)
                checks+=1
            for t in (0,1,2,10,100,1000,1000000):assert R(a,end+2*t)==R(a,end)+a*t
        if a>=7:
            d=(a-2)//2 if a%2==0 else a-2
            g=d*(d+1)-1 if a%2==0 else (a*d-1)//2
            m=d*g;assert m>=a and a*m*m==g*g*(a+2*m-2)
            assert m==tail(a,m%2)
            for t in (0,1,10,100,1000,1000000):assert R(a,m+2*t)==g*g+a*t
    print('ANCHORS_7',anchors(7));print('ANCHORS_8',anchors(8))
    print('WIDTH_ARITHMETIC_CHECKS',checks)
    for a in (7,8,9,10,11,12,20,100):print('a',a,'seed_count',len(anchors(a)),'tail',tail(a,0),tail(a,1))
if __name__=='__main__':main()
