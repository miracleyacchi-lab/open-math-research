from pathlib import Path

import re,ast
def certified(a,b,c):
 r=(a*b*c+a+b+c-3)//(a+b+c-2)
 def gate(u,v,w):
  t=min(u,r//(w//2))
  return u<=v and w>=2 and w%2==0 and t>=3 and 2*u*v<=2*r+t*(u+v-2)
 return gate(a,b,c) or gate(a,c,b) or gate(b,c,a)
def roster(a):
 L=ast.literal_eval(Path(f'roster{a}.txt').read_text())
 skip={10:{(10,7),(12,6),(10,1),(10,3),(10,4),(11,6),(29,6)},12:{(12,3),(12,6)}}[a]
 return [(b,d) for b,d in L if (b,d) not in skip and not certified(a,b,b+d)]
def passed(a,b,d):return Path(f'suffix-{a}-{b}-{b+d}.log').is_file()
