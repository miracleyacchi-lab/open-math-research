from explore import *
def randholes(r,p,rng):
    # p gaps >=2, add r-2p at random slots
    gap=np.ones(p,dtype=np.int64)*2
    for i in rng.integers(0,p,r-2*p):gap[i]+=1
    return (np.r_[0,np.cumsum(gap)[:-1]]+rng.integers(0,r))%r

def search(b,c,steps=100):
    r=(3*b*c+b+c)//(b+c+1);p=r-b;q=r-c;u=b-p;v=c-q
    rng=np.random.default_rng(2001+b*100+c);w=rng.integers(0,1009,r,dtype=np.int64)
    best=-1
    for it in range(steps):
        P=randholes(r,p,rng);Q=randholes(r,q,rng)
        M=mat(r,P,Q,w);rk=rank(M)
        best=max(best,rk)
        if rk==u*v:
            print('success',b,c,r,it, 'P',P.tolist(),'Q',Q.tolist(),flush=True);return
    print('fail',b,c,r,best,u*v,flush=True)
if __name__=='__main__':
    for b,c in [(6,8),(14,20),(15,20),(15,24),(20,24),(21,24),(24,35),(25,39),(27,35),(32,39),(32,55),(35,48),(35,54),(39,50),(49,55)]:search(b,c)
