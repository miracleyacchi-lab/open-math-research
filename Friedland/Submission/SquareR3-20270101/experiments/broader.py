import broad as a,random
exec('def distinct'+open('distinct.py').read().split('def distinct')[1].split('for x,y in')[0])
for line in open('/tmp/distlog'):
 if not line.startswith('miss'):
  x,y,n,t=map(int,line.split())
  if n<=12000 and n>8192:
   a.chk(x,y,y,t);a.improve('CheckBin%d.lean'%n);print(n,flush=True)
