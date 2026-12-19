#!/usr/bin/env python3
"""Count overlap with the existing PrimaryCut theorem, not a Lean dispatch proof."""
from collections import Counter
from itertools import product
from math import isqrt,gcd
from hashlib import sha256
import sys
from pathlib import Path
new=[]

def cut(b,c,r,s,p,m):
    return (b<=s+p and p<b and b<=m+p and s+(m+p-b)+1<=b and s+p+m<=min(c,r)
            and (b-s)*(c-s-p)<=r-s-p+m*(m+p-b))

C=Counter()
D=Counter()
H=sha256()
bits=list(product((0,1),repeat=3))
for a in range(25,48):
 for b in range(a,4*a):
    L=a+b-2
    T=(isqrt((a+3)**2+8*(a-7)*L)-a-3)//2
    for t in range(5,L-5):
        c=L+t
        assert b<c<(a-1)*(b-1)
        E=a*b*L//(2*L+t)
        j=1
        while j+1<a and (j+1)*(L-j)<=E:j+=1
        if E<=j*L: label='positive'
        elif t<=T: label='hall'
        else: label='paired'
        C[label]+=1
        C[label+'_receivers']+=a
        R=a*b-E
        assert R==(a*b*c+L+c-1)//(L+c)
        q,s=divmod(R,a)
        alt=all(cut(b,c,R,q+x,q+y,q+z) for x,y,z in bits)
        if R%a==0 or R%b==0: D[label+'_divisible']+=1
        if alt:
            D[label+'_eight_cuts']+=1
            if R%a or R%b:
                H.update(f"{label},{a},{b},{c},{R}\n".encode("ascii"))
            if R%a!=0 and R%b!=0:
                D[label+'_eight_new_after_divisibility']+=1
                D[label+'_eight_new_receivers']+=a
                if label=='paired':new.append((a,b,c,'eight'))
        if alt: continue
        # Reachable carry phase is exactly the multiples of gcd(s,a).
        seen=set()
        for phase in range(0,a,gcd(s,a)):
            x=(phase+s)//a
            y=((phase+s)%a+s)//a
            z=((phase+2*s)%a+s)//a
            seen.add((z,y,x))
        if all(cut(b,c,R,q+x,q+y,q+z) for x,y,z in seen):
            D[label+'_reachable_only']+=1
            if R%a!=0 and R%b!=0:
                D[label+'_reachable_new_after_divisibility']+=1
                D[label+'_reachable_new_receivers']+=a
                if label=='paired':new.append((a,b,c,'reachable'))
assert C["positive"]==259730 and C["hall"]==4495 and C["paired"]==28335
print(dict(C),dict(D),H.hexdigest())

assert len(new)==45 and len(set(new))==45
out=Path(sys.argv[1]); out.mkdir(exist_ok=True,parents=True)
(out/'PRIMARY-OVERLAP-45.tsv').write_text('a\tb\tc\tgate\n'+''.join(f'{a}\t{b}\t{c}\t{k}\n' for a,b,c,k in new))
for block in range(3):
    lines=['import PacketCanonical','','namespace RectangularH3.Centered.PrimaryOverlap','set_option maxRecDepth 6000','']
    for a,b,c,k in new[block*15:(block+1)*15]:
        n=f'grid_{a}_{b}_{c}'
        lines += [f'theorem {n} : GridSpan {a} {b} {c} (expected {a} {b} {c}) := by',
                  '  apply RectangularH3.Packet.canonical_gate',
                  '  · exact ⟨by decide,by decide,by decide,by decide⟩',
                  '  · decide +kernel',f'#print axioms {n}','']
    lines+=['end RectangularH3.Centered.PrimaryOverlap','']
    (out/f'CenteredPrimaryOverlap{block}.lean').write_text('\n'.join(lines))
