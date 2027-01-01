exec(open('nine.py').read().split('for t in range')[0])
import random
def distinct(x,y,z,t):
 n,r=a.dimensions(x,y,z)
 rand=random.Random(t)
 return list(zip(*(rand.sample(range(1,1<<d),r) for d in [x,y,z])))
a.make=distinct
for x,y in [(9,28),(8,33),(8,34),(13,27),(14,26),(20,21),(15,26),(11,31),(21,23),(23,23),(12,33),(12,34),(10,36),(10,37),(13,30),(14,26),(18,26),(19,23),(23,24),(22,25),(13,33),(18,28),(21,26),(22,26),(9,41),(23,26)]:
 n=x*y*y
 for t in range(15):
  if test(x,y,t):
   print(x,y,n,t,flush=True)
   if n<8192:a.chk(x,y,y,t);a.improve('CheckBin%d.lean'%n)
   break
 else:print('miss',x,y,flush=True)
