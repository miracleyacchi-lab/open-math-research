import sys
from pathlib import Path
exec(Path('h3-publish-0158/Audit/band-cheap-census.py').read_text().split('tot=')[0])
def match(a,b,c,r):return a*b <= r+min(a//2,b//2,r//c)*(a+b-2)
rest=[(a,b,c) for a,b,c in rows if not any(hits(a,b,c))]
cand=[(a,b,c) for a,b,c in rest if any(match(*x,expected(a,b,c)) for x in [(a,b,c),(a,c,b),(b,c,a)])]
print(len(rest),len(cand),len(rest)-len(cand),cand)
