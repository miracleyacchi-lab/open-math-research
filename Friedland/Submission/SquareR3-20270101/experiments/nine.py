import ctypes as c,anchors as a
rank=c.CDLL('./rank.so').rank_rows
def test(x,y,t):
 n,r=a.dimensions(x,y,y);b=((n+63)//64)*8
 rows=b''.join(k.to_bytes(b,'little') for k in a.cols(x,y,y,a.make(x,y,y,t)))
 return rank(n,len(rows)//b,c.create_string_buffer(rows))==n
for t in range(3,200):
 if test(9,28,t):
  print('found',9,28,7056,t,flush=True);break
