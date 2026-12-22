"""PAPER / NECESSARY-gate screen only. Not the exact P37 predicate, not Lean."""
from collections import Counter
from itertools import permutations
from pathlib import Path

def rank(a,b,c): return (a*b*c+a+b+c-3)//(a+b+c-2)
def pencil(a,b,c,r):
    if c<2 or c%2: return False
    t=min(a,r//(c//2))
    return t>=3 and 2*a*b<=2*r+t*(a+b-2)
def match(a,b,c,r):
    return a*b<=r+min(a//2,b//2,r//c)*(a+b-2)
def spare(a,b,c,r): return b*c<=r+(r//a)*(b+c-2)

counts=Counter()
out=[]
for a in range(9,65):
 for b in range(a,1001):
    l=a+b-2; m=(a-1)*(b-1)
    for t in range(4,(a-1)//2+1):
      e=t*(l-t+1)
      if e<=0:continue
      c=min(m-1,a*b*l//e-l)  # highest point in this rank plateau if nonempty
      if not (max(b,l)+1<=c<m):continue
      r=rank(a,b,c)
      if a*b-r!=e:continue
      assert c+1>=m or rank(a,b,c+1)!=r
      n=t*c-r
      if n<=0:continue
      u,q=divmod(n,t-1)
      if q==0:continue
      d=c-l
      paper=[]
      if a<=24 and d<=4: paper.append('1')
      if 13<=a<=24 and b<=64: paper.append('2')
      if 5<=a<=12 and b<=40: paper.append('3')
      if 2*b>(a*d-1)*(2*a-4+d): paper.append('4')
      key='V24-7.32:'+(','.join(paper) or 'none')
      counts[key]+=1
      axes=((a,b,c),(a,c,b),(b,c,a))
      gates=any(pencil(*dims,r) or match(*dims,r) for dims in axes) or spare(a,b,c,r) or spare(b,a,c,r)
      if not gates:
        counts[key+'|cheap-survivor']+=1
        out.append((a,b,c,t,r,e,u,q,key))
root=Path(__file__).resolve().parent
(root/'OUTER-SCREEN.tsv').write_text('a\tb\tc\tt_eq\tR\tE\tu\tq\tPaper\n'+''.join('\t'.join(map(str,x))+'\n' for x in out if x[:3] in {(13,101,117),(13,107,124),(9,37,45),(9,51,63)}))
for k,v in sorted(counts.items()):print(k,v,sep='\t')
