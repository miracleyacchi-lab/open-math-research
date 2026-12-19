"""Independent exact census of the paired shapes in the named widths.
This checks counts, not the Lean proofs for those widths.
"""
import argparse

SAMPLE_WIDTHS={(25,76),(25,77),(25,99),(31,55),(36,102),(42,139),(47,187)}

def count(a,b):
    L=a+b-2
    ans=0
    for t in range(1,L-5):
        E=a*b*L//(2*L+t)
        j=E//L
        ans+=2*(a-7)*L<t*(t+a+3) and 1<=j<a and j*L<E<(j+1)*(L-j)
    return ans

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--ranges",nargs="*",default=[],metavar="A:LO:HI")
    args=p.parse_args()
    widths=set(SAMPLE_WIDTHS)
    for x in args.ranges:
        a,lo,hi=map(int,x.split(":"))
        assert 25<=a<=47 and a<=lo<=hi<4*a
        widths.update((a,b) for b in range(lo,hi+1))
    print("named widths",len(widths),"paired shapes",sum(count(a,b) for a,b in sorted(widths)))
    all_=tuple((a,b) for a in range(25,48) for b in range(a,4*a))
    print("all widths",len(all_),"nonempty widths",sum(count(a,b)>0 for a,b in all_),
          "all paired shapes",sum(count(a,b) for a,b in all_))
if __name__=="__main__":
    main()
