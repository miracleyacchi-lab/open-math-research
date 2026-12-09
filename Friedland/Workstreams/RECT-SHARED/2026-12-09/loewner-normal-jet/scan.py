from dense import *
import sys

def run(lo,hi):
    stats=[0,0,0,0];fail=[]
    for b in range(lo,hi+1):
        batch=[0,0,0,0]
        for c in range(b+1,2*b-2):
            r=(3*b*c+b+c)//(b+c+1);p0=r-b;q0=r-c;u=2*b-r;v=2*c-r;sig=r*(b+c+1)-3*b*c
            assert 1<=q0<=p0 and u>=1 and v>=u and p0>=u and u*v-r==p0*q0-sig
            t,U,V,w=inputs(b,c,r);ok=[]
            for p in (1009,1013):
                M,rd,*_=jet(t,U,V,w,p)
                rk=rank(M,p);ok.append(rd==min(r,u*v) and rk==u*v)
                if not ok[-1]:print('single failure',b,c,p,rd,min(r,u*v),rk,u*v,flush=True)
            batch[0]+=1;batch[1]+=all(ok);batch[2]+=any(ok);batch[3]+=(sig==0 and any(ok))
            if not any(ok):fail.append((b,c))
        print('b',b,'counts total/both/either/perfect-pass',batch,flush=True)
        for j in range(4):stats[j]+=batch[j]
    print('TOTAL',lo,hi,stats,'fails',fail,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
