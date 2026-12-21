"""Split timed-out mark interval without changing tapes or any target."""
from pathlib import Path
import sys
s=Path(__file__).resolve().parent.parent
src=s.parent.parent/'h3-publish-1703/BAND'
r,l=map(int,sys.argv[1:])
u=r+2; h=l+6
def bname(p,q,ver): return f'BandFolded{r}To{u}Mark{p}To{q}{ver}'
old=bname(l,h,1703)
for p,q in ((l,l+3),(l+3,h)):
 new=bname(p,q,2258)
 for f in ('','Entry'):
  a=(src/(old+f+'.lean')).read_text()
  a=a.replace(old,new).replace(f'N{r}T{l}',f'S{r}T{p}').replace('b : Fin 6','b : Fin 3').replace(f'⟨{l}+b.val',f'⟨{p}+b.val').replace(f'marks{l}to{h}_1703',f'marks{p}to{q}_2258')
  (s/(new+f+'.lean')).write_text(a)
