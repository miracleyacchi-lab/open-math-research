"""Exact profile intervals for rectangular H3 row #4's D<=7 branch.
No width sweep or tangent-rank test. Pinned rank-path classification lives in
first-gap-and-widthfree-third/nine-twentyfour.js (86a6ee842647...).
"""
import argparse
import json

def profile(a,D,y,h):
    t=2*D+y
    e=a*y-4*h
    assert e>0
    s=2*a-4+t
    A=a*t*s
    lo=max(600,(A-(e+4)*s)//(2*(e+4))+1)
    hi=(A-e*s)//(2*e)
    lo+=(D-lo)%2
    hi-=(hi-D)%2
    if lo>hi:
        return None
    def ok(b):
        assert b%2==D%2
        R=a*((b+D)//2)+h
        L=a+b-2
        c=L+t
        S=L+c
        E=a*b-R
        return (600<=b and 13<=a<=24 and L+5<=c and c+6<=2*L and
                4*t<=3*b and a<=b<c<(a-1)*(b-1) and E>3*b and
                (R-1)*S<a*b*c<=R*S)
    assert ok(lo) and ok(hi)
    assert not ok(lo-2) and not ok(hi+2)
    return (lo,hi)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("replay")
    f=p.parse_args()
    ledger=json.load(open(f.replay))
    hall={tuple(key) for key in ledger["exceptional"]}
    counts={"COMMON":[],"HALL":[]}
    for a in range(13,25):
        for D in range(8):
            for y in range(1,5):
                for h in range(1,a):
                    key=(a,D,y,h)
                    if 2*D+y<5 or a*y-4*h<=0:
                        continue
                    interval=profile(*key)
                    if interval is None:
                        continue
                    lo,hi=interval
                    counts["HALL" if key in hall else "COMMON"].append((*key,lo,hi))
    for k,rows in counts.items():
        print(k,"profiles",len(rows),"formats",sum((row[-1]-row[-2])//2+1 for row in rows),
              "last endpoints", [row for row in rows if row[-1]==max(x[-1] for x in rows)])
    print("HALL rows (a,D,y,h,b_min,b_max):")
    for row in counts["HALL"]: print(*row)

if __name__=="__main__":main()
