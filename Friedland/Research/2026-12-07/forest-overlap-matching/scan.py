from itertools import permutations
from collections import Counter

def menu(A,B,C,r):
    if r%B:return set()
    m=r//B;q=A-m
    if q<2 or m<1 or C<m:return set()
    ans=set()
    # Evaluate both adjacent integers; not an exhaustive search over k.
    for k in {m//q,(m+q-1)//q}:
        if k<2 or B<k+2:continue
        d=max(0,C-(k+1)*m);n=(B-k-2)*m;e=k*q-m
        if e==0 and q>=k and q*d<=k*m+n:ans.add('old')
        if 1<=e<=k-1 and (k-2)*q>=e and q*d<=min(q,k-e)*m+n:ans.add('overlap')
        if e<0:
            tau=min(-e,q);kap=min(k,q-tau);R=tau*min(m,d)+min((q-tau)*d,kap*m)
            if q*d<=R+n:ans.add('complement')
    return ans

def main():
    count=Counter(); examples={}
    for a in range(5,21):
        for b in range(a,41):
            for c in range(b,(a-1)*(b-1)+1):
                abc=a*b*c;s=a+b+c-2;r=(abc+s-1)//s
                count['total']+=1; hit=set().union(*(menu(A,B,C,r) for A,B,C in set(permutations((a,b,c)))))
                if 'old' in hit:count['old']+=1
                elif hit:
                    count['new_union']+=1;count['new_overlap']+='overlap' in hit;count['new_complement']+='complement' in hit
                    count['new_both']+=len(hit)==2;count['new_perfect']+=r*s==abc
                    count['new_no_middle_div']+=r%b!=0
                    if r*s==abc:
                        for h in sorted(hit):
                            if h not in examples:examples[h]=[]
                            if len(examples[h])<8:examples[h].append((a,b,c,r))
    print(dict(count)); print(examples)
if __name__=='__main__':main()
