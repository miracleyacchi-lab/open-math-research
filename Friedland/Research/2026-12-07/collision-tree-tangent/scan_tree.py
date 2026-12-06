from collections import Counter
from itertools import permutations

def exp_rank(a,b,c):
    s=a+b+c-2
    return (a*b*c+s-1)//s

def uniform(a,b,c,r):
    if r%b:return 0
    m=r//b;q=a-m
    if 1<=m<=q and 2*m<=c:return 1
    if 1<=m<=2*(q-1) and 3*m<=c:return 2
    return 0

def block_gain(m,q,level):
    # (active right-label count, total additional dimensions after diagonals)
    if level==0:
        return ((m if m>=2 else 0),m*max(0,min(m,q)-1))
    l=m//2;h=m-l
    if level==1:
        return ((m if l and h else 0),l*min(h,max(0,q-1))+h*min(l,max(0,q-1)))
    return (sum(t for t in (l,h) if t>=2),sum(t*max(0,min(t,q)-1) for t in (l,h)))

def cap(a,b,c,r,ms,offsets,levels):
    # each offset distinct and nonzero, so at a target the source groups are disjoint
    B=0
    for j,m in enumerate(ms):
        q=a-m;s=c-m;N=r-m
        if q==0 or s==0:continue
        n,g=0,0
        for off,level in zip(offsets,levels):
            ni,gi=block_gain(ms[(j-off)%b],q,level);n+=ni;g+=gi
        if n>s:return None
        B+=max(0,q*s-N-g)
    return B

def menu(a,b,c,r):
    m,h=divmod(r,b)
    if m<1 or m>=a:return None,None
    ms1=[m]*(b-h)+[m+1]*h
    ms2=[m+(int((j+1)*h//b)-int(j*h//b)) for j in range(b)]
    one=two=None
    for ms in [ms1,ms2]:
        for off in range(1,min(b,5)):
            v=cap(a,b,c,r,ms,(off,),(0,))
            if v is not None:one=v if one is None else min(one,v)
        for o,p in permutations(range(1,min(b,5)),2):
            v=cap(a,b,c,r,ms,(o,p),(1,2))
            if v is not None:two=v if two is None else min(two,v)
    return one,two

if __name__=='__main__':
    counts=Counter(); examples=[]
    for a in range(5,15):
      for b in range(a,31):
       for c in range(b,(a-1)*(b-1)+1):
        r=exp_rank(a,b,c);S=a+b+c-2
        counts['all']+=1
        # all orientations for uniform theorem
        uu=[uniform(x,y,z,r) for x,y,z in permutations((a,b,c))]
        if 1 in uu:counts['uniform_one_any_axis']+=1
        if 2 in uu:counts['uniform_two_any_axis']+=1
        if any(uu):counts['uniform_union_any_axis']+=1
        if 2 in uu and 1 not in uu:counts['uniform_two_only_any_axis']+=1
        if uniform(a,b,c,r)==2:counts['two_sorted']+=1
        if r*S==a*b*c and uniform(a,b,c,r)==2:counts['two_sorted_perfect']+=1
        one,two=menu(a,b,c,r)
        if one==0:counts['one_cyclic_sorted']+=1
        if two==0:counts['two_cyclic_sorted']+=1
        if two==0 and one!=0:
            counts['two_additional_sorted']+=1
            if r%b:counts['two_additional_mixed_sorted']+=1
            if r*S==a*b*c:counts['two_additional_perfect_sorted']+=1
            if len(examples)<15:examples.append((a,b,c,r,one,two))
        if min([v for v in [one,two] if v is not None] or [1])==0:counts['cyclic_union_sorted']+=1
    print(dict(counts));print('examples',examples)
