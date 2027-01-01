from math import prod
from search import prime
def run(d):
    H=(3**d).bit_length()
    count=0
    hits=[]
    def step(last,u,h,r,P,B,path):
        nonlocal count
        count+=1
        if P>=B:return
        e=r+d
        if e>=2 and h==(2 if e%2 else 1) and P*(3**e+1)==B*3**e:hits.append((e,path))
        if h<=1:return
        M=h*B//(B-P)
        if M>=3**max(97,e):raise ValueError((d,path,M))
        if M<=last:return
        ds=[1]
        for v in u:ds += [b*v for b in ds if b*v<=(M+1)//2]
        for v in ds:
            for i in range(1,h):
                z=v<<i
                j=0
                while z<=M+1:
                    if z-1>last and prime(z-1):
                        step(z-1,[p for p in u if v%p]+[z-1],h-i,r+j,P*z,B*(z-1),path+[z-1])
                    z*=3;j+=1
    step(3,[],H,0,3**d,2**H,[])
    assert all(e<=96 for e,path in hits)
    print(d,count,hits[:10],flush=True)
if __name__=='__main__':
    for d in range(1,10):run(d)
