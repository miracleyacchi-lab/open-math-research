"""Arithmetic-only census of the verified BAND roster using the new Valid gate."""
import hashlib, pathlib, sys
p=pathlib.Path(sys.argv[1]); d=p.read_bytes()
sha='39124d88bc71aa5e6093a5f2f211a8b7333ee9ae3e02cf29609919a955ef9578'
assert hashlib.sha256(d).hexdigest()==sha
rows=[tuple(map(int,l.split())) for l in d.splitlines()]
assert len(rows)==len(set(rows))==980
def L(a,b):return a+b-2
def expected(a,b,c):return -(-a*b*c//(L(a,b)+c))
def pencil(a,b,c,r):
    if not(a<=b and c>=2 and c%2==0):return False
    t=min(a,r//(c//2))
    return 3<=t and 2*a*b<=2*r+t*L(a,b)
def spare(a,b,c,r):return b*c<=r+(r//a)*L(b,c)
def hits(a,b,c):
    r=expected(a,b,c)
    return (any(pencil(*x,r) for x in ((a,b,c),(a,c,b),(b,c,a))),
            spare(a,b,c,r) or spare(b,a,c,r))
tot=[0,0,0,0]
for a,b,c in rows:
    e=a*b-expected(a,b,c)
    assert 13<=a<=b<c<(a-1)*(b-1) and c>=L(a,b)+5 and 2*b<e<=3*b
    x,y=hits(a,b,c)
    tot[0]+=x;tot[1]+=y;tot[2]+=x and y;tot[3]+=not(x or y)
print(f"input SHA256 {sha}; rows {len(rows)}")
print("Pencil, Spare, intersection, remaining",*tot)
print("G29 (25,47,75):",hits(25,47,75))
print("BAND pilot (13,13,95):",hits(13,13,95))
assert tot==[10,129,0,841]
