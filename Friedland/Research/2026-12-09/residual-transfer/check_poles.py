"""Strengthened receiver-rank certificates, reusing the exact paired-pole source.
Pass the path to paired-pole-completion/verify.py as argv[1].
"""
import importlib.util, sys
import numpy as np
s=importlib.util.spec_from_file_location('old',sys.argv[1]);v=importlib.util.module_from_spec(s);s.loader.exec_module(v)

def gradients(F):
    return np.c_[np.einsum('apk,k->ap',F[:,:,:3],v.Z0[-1]),F[:,3,:]].T

def extended(groups,p):
    M=[]
    for own,i in [(-1,0)]+[(g,i) for g in range(len(groups)) for i in range(5)]:
        F=v.base(p) if own==-1 else v.local(*groups[own],i,p)
        yy=v.Y0[:3] if own==-1 else groups[own][0];R,_=v.Rchart(yy,0*yy,i,p)
        Hs=[F[:,:,:3]]
        for j,(Y,Z) in enumerate(groups):
            if j==own: Hs.append(F[:,:,3:]);continue
            T=v.cross(R,Y,Z)%p; assert v.rank(T,p)==30
            Hs.append(np.einsum('aph,hk->apk',R,(v.inv(T,p)@v.rhs(F,Y,Z,p)%p).reshape(5,6))%p)
        FF=np.concatenate(Hs,axis=2)%p
        XX,Yall,Zall=v.full_factors(groups)
        assert not np.any(np.einsum('apk,ip,ik->ia',FF,Yall,Zall)%p)
        start=0 if own==-1 else 4+15*own+3*i
        for j,x in enumerate(v.X3):
            assert not np.any(np.einsum('a,apk,k->p',x,FF,Zall[start+j])%p)
            assert not np.any(np.einsum('a,apk,p->k',x,FF,Yall[start+j])%p)
        M.append(gradients(FF))
    return v.rank(np.concatenate(M,axis=1),p)

for p in (1009,1013):
    for own in (0,1):
        other=1-own;cols=[]
        for i in range(5):
            F=v.local(v.YY[own],v.ZZ[own],i,p)
            R,dR=v.Rchart(v.YY[own],v.VV if own else 0*v.VV,i,p)
            T=v.cross(R,v.YY[other],v.ZZ[other])%p
            dT=(v.cross(dR,v.YY[other],v.ZZ[other])+v.cross(R,v.VV if other else 0*v.VV,v.ZZ[other]))%p
            K=v.ker(T,p);C=v.ker(T.T,p);assert K.shape==C.shape==(30,1)
            L=C.T@dT@K%p;rhs=C.T@v.rhs(F,v.YY[other],v.ZZ[other],p)%p
            assert L[0,0] and rhs[0]
            H=np.einsum('aph,hk->apk',R,(K@v.inv(L,p)@rhs%p).reshape(5,6))%p
            cols.extend(H[:,3,:])
        R0=v.rank(np.array(cols).T,p);assert R0==6
        print('pole-both-components',p,own,R0)
        R0=extended([(v.YY[own],v.ZZ[own])],p);assert R0==11
        print('regular-singleton',p,own,R0)
    groups=[(v.YY[0],v.ZZ[0]),(v.YY[1]+v.VV,v.ZZ[1])]
    R0=extended(groups,p);assert R0==17
    print('regular-two-groups',p,R0)
