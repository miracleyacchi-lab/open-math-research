"""GF(2) packed rank and tangent-column construction; taken from the locally executed verify.py."""
def rank2(cols):
    piv={}
    for v in cols:
        while v:
            i=v.bit_length()-1
            if i not in piv:
                piv[i]=v; break
            v^=piv[i]
    return len(piv)

def tangent_cols(fac,a,b,c):
    for x,y,z in fac:
        yz=sum(1<<(j*c+k) for j in y for k in z)
        for i in range(a):yield yz<<(i*b*c)
        xz=sum(1<<(i*b*c+k) for i in x for k in z)
        for j in range(b):yield xz<<(j*c)
        xy=sum(1<<(i*b*c+j*c) for i in x for j in y)
        for k in range(c):yield xy<<k
