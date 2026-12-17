"""C arithmetic census only. No donor masks, no ranking computation."""
from collections import Counter
from pathlib import Path
rows=[tuple(map(int,line.split())) for line in Path('census_rows.tsv').read_text().splitlines()]
hits={(a,2*i-p) for a,p,l,h in rows for i in range(l,h+1)}
assert len(rows)==126 and sum(h-l+1 for a,p,l,h in rows)==len(hits)==7995
cnt=Counter()
neg=set()
fixtures={(10,10),(11,16),(12,12),(12,14)}
otherjoint={(9,9),(19,22),(20,20),(24,24)}
for a in range(9,116):
 for b in range(a,(3*a-1)*(2*a-1)//2+1 if a<25 else 696):
    L=a+b-2;c=L+3
    R=(a*b*c+L+c-1)//(L+c);E=a*b-R
    cnt['pairs']+=1
    if R%a==0:cnt['divisible']+=1;continue
    if b>=17 and R==(a*(2*b+3)+3)//4:cnt['direct']+=1;continue
    s=1
    while s+1<a and (s+1)*(L-s)<=E:s+=1
    assert s*(L-s+1)<=E<(s+1)*(L-s)
    if E<=s*L:
        cnt['nonnegative']+=1
        if s*c<=R or s<=5:cnt['easy_positive']+=1
        else:cnt['thin_inside_window']+=1
        continue
    if (a,b) in fixtures:cnt['old_four']+=1;continue
    neg.add((a,b))
assert hits<=neg and otherjoint<=neg-hits
outside=neg-hits
wing={(a,b) for a,b in outside if 13<=a<=24 and b<=64}
assert len(neg)==8606 and len(outside)==611 and len(wing)==132
assert otherjoint-wing=={(9,9)}
print(sorted(cnt.items()))
print('negative callback',len(neg),'interval domain',len(hits),'difference',len(outside))
print('difference: archived wing',len(wing),'binary point',1,'before ANY other filters',len(outside-wing-otherjoint))
