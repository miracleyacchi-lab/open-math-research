from collections import Counter
from anchor_scan import anchors, incoming, R, rmin, first
from reduced_border_exact import rmin as rmin2

def edge(a,m):
    if m>a:
        l=R(a,m)-R(a,m-1)
        if 1<=l<=a and R(a,m-1)>=rmin(a,m-1,l):return 1
    if m>=a+2:
        l=R(a,m)-R(a,m-2)
        if 4<=l<=a and R(a,m-2)>=rmin2(a,m-2,l):return 2
    return 0

def main():
    total=Counter();rows=[];new=[]
    for a in range(9,101):
        aa=anchors(a);c=Counter()
        for m in aa:
            c['previous']+=1
            old=bool(incoming(a,m,1));now=bool(edge(a,m));assert not old or now
            c['separate']+=old;c['exact']+=now;c['remaining']+=not now
            c['initial']+=m<=a+1
            if m>a+1:
                b=m-2;l=R(a,m)-R(a,b);assert l>=4
                c['dimension_impossible']+=R(a,b)<rmin2(a,b,l)
            if now and not old and len(new)<12:new.append((a,m-2,m,R(a,m)-R(a,m-2),R(a,m-2),rmin2(a,m-2,R(a,m)-R(a,m-2))))
        assert c['remaining']==c['initial']+c['dimension_impossible']
        total.update(c)
        if a in (9,10,11,12,13,14,15,16,20,30,50,100):rows.append((a,c['previous'],c['separate'],c['exact'],c['remaining']))
    print('EXACT_COUNTS',dict(total))
    print('TABLE a previous separate exact remaining',rows)
    print('NEW_SHARED_LAST_POINT_EXAMPLES',new)
if __name__=='__main__':main()
