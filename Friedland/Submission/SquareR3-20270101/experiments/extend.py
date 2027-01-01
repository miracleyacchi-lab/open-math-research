import ctypes as c, random, anchors as a
from pathlib import Path
rank=c.CDLL('./extend.so').trace_rows
def search(x,y,seeds=8):
 n,r=a.dimensions(x,y,y); b=((n+63)//64)*8; bits=n.bit_length()
 for t in range(seeds):
  rand=random.Random(t)
  p=list(zip(*(rand.sample(range(1,1<<d),r) for d in [x,y,y])))
  buf=c.create_string_buffer(b*r*(x+2*y))
  for i,z in enumerate(a.cols(x,y,y,p)):
   buf[b*i:b*(i+1)]=z.to_bytes(b,'little')
  trace=(c.c_int*(r*(x+2*y)))()
  l=rank(n,len(trace),buf,trace)
  del buf
  if l:
   assert len({v for v in trace[:l] if v>=0})==n
   op=0
   for v in reversed(trace[:l]):op=(op<<bits)|(v if v>=0 else (1<<bits)-1)
   a.op=lambda *args:(n,len(trace),l,0,op,p)
   a.chk(x,y,y,t);a.improve('CheckBin%d.lean'%n)
   print(x,y,n,t,l,bits,flush=True);return
 print('miss',x,y,flush=True)
for x,y in [(13,36),(17,35),(13,41),(11,45),(20,34),(12,45),(12,46),(13,48)]:search(x,y)
