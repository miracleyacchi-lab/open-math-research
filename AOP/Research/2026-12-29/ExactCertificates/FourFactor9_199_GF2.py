# Exact independent rank replay over GF(2), with Python arbitrary-precision bitsets.
# The integer witness values match the GF(251) minor, then reduce all 6567 columns mod 2.
import hashlib,itertools,time
n,r,p,seed=9,199,251,20261229233504
mask=(1<<64)-1
x=seed
raw=bytearray()
for s in range(r):
    for j in range(4):
        raw.append(1)
        for a in range(1,n):
            x=(x+0x9E3779B97F4A7C15)&mask
            z=((x^(x>>30))*0xBF58476D1CE4E5B9)&mask
            z=((z^(z>>27))*0x94D049BB133111EB)&mask
            raw.append((z^(z>>31))%p)
assert hashlib.sha256(raw).hexdigest()=="bd1a0f001ec53c0d63891cde036b0e5d1444c19548dde5fb4309a2a9293f5bb6"
idx=list(itertools.product(range(n),repeat=4))
b=[0]*len(idx)
H=hashlib.sha256()
count=0
used=[]
t=time.monotonic()
def consume(v):
    global count
    literal=v.to_bytes((len(idx)+7)//8,'little')
    H.update(literal)
    while v:
        j=v.bit_length()-1
        if not b[j]:
            b[j]=v
            used.append(count)
            break
        v^=b[j]
    count+=1
def asbits(a):
    return int.from_bytes(a, 'little')
for s in range(r):
    z=s*4*n
    v=[[raw[z+j*n+k]&1 for k in range(n)] for j in range(4)]
    columns=[bytearray((len(idx)+7)//8) for _ in range(4*n-3)]
    for i,u in enumerate(idx):
        aa,bb,cc,dd=(v[j][k] for j,k in enumerate(u))
        prod=[bb*cc*dd,aa*cc*dd,aa*bb*dd,aa*bb*cc]
        maskbit=1<<(i&7)
        if aa*bb*cc*dd:
            columns[0][i//8]|=maskbit
        for j,k in enumerate(u):
            if k and prod[j]:
                columns[j*(n-1)+k][i//8]|=maskbit
    for tcol in columns:
        consume(asbits(tcol))
print('columns',count,'GF2 rank',len(used),'columnmajor bit SHA',H.hexdigest(),
       'selected_columns SHA',hashlib.sha256(b''.join(i.to_bytes(2,'little') for i in used)).hexdigest(),
       'seconds',round(time.monotonic()-t,3))
raise SystemExit(int(len(used)!=n**4))
