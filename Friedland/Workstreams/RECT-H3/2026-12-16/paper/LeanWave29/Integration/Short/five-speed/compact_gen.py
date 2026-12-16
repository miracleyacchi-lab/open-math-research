"""Optional fast equivalent of orbit_five28.make; emit the same Lean bytes."""
from make import g, np, sys
raw=g.pack
serialize=g.serialize
def fastpack(ds,bits):
 if bits==12 and isinstance(ds,np.ndarray):
  # Serialize the 12-bit lane expression directly as 2 base-five symbols per byte.
  s=ds[::2].copy()
  t=ds[1::2]
  s[:t.size]+=5*t
  return (s+97).astype(np.uint8)[::-1].tobytes().lstrip(b'a').decode('ascii') or 'a'
 if bits==16:
  values=list(ds)
  assert all(0<=x<65536 for x in values)
  return int.from_bytes(np.asarray(values,dtype='<u2').tobytes(),'little')
 return raw(ds,bits)
g.pack=fastpack
g.serialize=lambda x:x if isinstance(x,str) else serialize(x)
if __name__=='__main__': g.render(*sys.argv[1:3],*map(int,sys.argv[3:]))
