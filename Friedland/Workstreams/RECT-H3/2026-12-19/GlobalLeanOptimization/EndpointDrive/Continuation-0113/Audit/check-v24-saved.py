from pathlib import Path
import sys
R = Path(sys.argv[1])
read = lambda p: (R/p).read_text(encoding='utf-8')
pdf_tex = read('Friedland-V24.tex')
xt = read('simple/X.tex').strip()
assert xt in pdf_tex
old = {tuple(map(int, l.split())) for l in read('src23/wopt.2.rem').splitlines()}
rows = [tuple(map(int,l.split())) for l in read('simple/final.rem').splitlines()]
new = set(rows)
assert len(rows) == len(new) == 8279 and len(old) == 11981 and new < old
assert len({row[:3] for row in rows}) == len(new)
assert (R/'simple/audit.rem').read_bytes() == (R/'simple/final.rem').read_bytes()
assert (R/'simple/audit.log').read_bytes() == (R/'simple/final.log').read_bytes()
l = list(map(int, read('simple/final.log').split()))
visited, x3_cover, x3_boxes, points, others = l[:5]
hist = l[5:]
expected = sum(29*a*(33*a-25)//2 for a in range(25,164))
assert (visited,x3_cover,x3_boxes,points,others)==(1689737,468182366,121669,292304,221568034)
assert x3_cover+others+points == expected == 690042704 and sum(hist)==points
def paper_gate(a,b,c,r):
    for x,y,z in ((a,b,c),(a,c,b),(b,c,a)):
        L = x+y-2
        t = max(2,(2*(x*y-r)+L-1)//L)
        u = min(x,r-z//2*t) if z%2 else 0
        if 2<=t<=x and 0<=u<=x and z//2*t+u<=r and 2*(x*y-r)<=t*L and (z%2==0 or (x-u)*(y-u)<=r-u):
            return True
    return False
for T,n in ((old,15),(new,14)):
    yes=0
    for a,b,t,*_ in T:
        L=a+b-2
        c=L+t
        r=a*b-a*b*L//(L+c)
        yes+=paper_gate(a,b,c,r)
    assert yes==n
    print('direct_before=%d V11=%d direct_after=%d'%(len(T),yes,len(T)-yes))
print('visits=%d X3_boxes=%d X3_points=%d others=%d leaves=%d total=%d' %
      (visited,x3_boxes,x3_cover,others,points,expected))
print('No full search, no Lean or physical eligibility claim.')
