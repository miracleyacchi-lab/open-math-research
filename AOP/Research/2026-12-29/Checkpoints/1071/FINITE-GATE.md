# Exact grouped finite capacity checks, two order5 explicit polynomial representatives
2027-01-01. New finite count evidence for theorem candidate SHA dcf1b1524e247b1987549757ccf221a9252f3ff843a957230b41ad25617c8df4. Uses FIRST sample of each sign from its exact arithmetic source (no new sample search). Unlike the prior rational limit regression, this reconstructs all relevant finite actual onecopy/C0, variable E Hamming sectors, and CP1016 collective growing-room extra roles/tail counts by **grouped integer multiplicities**, because B and slot counts astronomical. No loop proportional to original B, h, slot, or room counts and no tensor matrix. Actual proof of coordinate rosters via accepted Hamming gate, not enumeration of ~10^24 sites. Independent review still needed before reporting new rank count.
Upper example K22000001,Z21, room−1386000063, n5082000226, leftover2310000103 donors, restricted tail10164000452 selected distinct F rows; one actual p_* outside leftovers. LEFT vloc50820002263,Tloc41118001831, extra rows conservative1386000064 for common+reserve-specific (allows no reuse of existing y_D if desired). Its exact H0=6366916433974737970375313424316 > forced=2042124229420151042856118167. All 102/102 finite integer predicates true. Lower K22000013,Z21, true room+2310001365, n25410015010,leftover4620002729; all 100/100 finite integer predicates true. For both signs actual gigantic n/room still fit because u huge and safe C0 counts; no bounded-component refinement consumed, only original collective CP1016 actual gate and accepted nonfused Hamming. 
Proof of grouped coverage: E widths base6 plus final remainder, h_j balanced first high-count; hence only three nonempty (w_j,h_j) groups, exact total multiplicities. Reserve/cyclic/F role max bounds conservative, sums exact. H_j color class lower via actual coordinate sizes, same-rest pair bound, per-row neutrals by m_rho<=safe, actual mask/star/bridge/Hall/tail/sharing as original accepted gates. Upper named C0 common-radial q_* + s specific neutral labels counted only once per actual label, extra selected rows conservative s+1. Lower new-point all selected F indices distinct as original CP1016, no shared-F0 refinement needed. Original sample integer identities independently reconstructed. 
Code payload SHA 1bcff263f2a6617b62b6186482ebfe05024e1a31012c4aaf2787b753c7c76133; exact raw stdout SHA d65346c3c7842d4d05c32c2af257b2f115a19d33afc8ff5360d2438c4846b611 (40569 ASCII bytes); return code0. Raw preserves actual huge operands of all predicate checks; DO NOT parse big integers with binary64. Local geometric assumptions still follow analytic gate and actual prior proofs, not numerical rank sampling.
--- BEGIN EXACT verify_order5_finite_grouped.py ---
#!/usr/bin/env python3
"""Grouped exact finite capacity checker of first polynomial order5 examples.
No tensor computation or enumeration proportional to B/slots/room. Uses exact
multiplicities of three E block classes. CP1031 actual Hamming + CP1016 collective
shared-point gate, not new bounded-component refinement."""
from fractions import Fraction as F
import math,json,operator
def inputs(sign):
    if sign==1:
        K=22000001;alpha=52500011;beta=2499991;Z=21
    else:
        K=22000013;alpha=17333347;beta=2999991;Z=21
    W=5*K;z=K*Z;S=alpha+beta
    if sign==1:
        core=(alpha*z+1,z,S*z-1,beta*z+1)
        u=(W*z-28)//11;D=11*K*z*z;n=11*z-5;sig=3*z;v=K*z*z-5*z
    else:
        core=(S*z-1,z,5*(alpha*z+1),beta*z+1)
        u=(W*z-24)//11;D=55*K*z*z;n=55*z-5;sig=-5*z;v=5*K*z*z-25*z
    m=v-u;p=2*m+n;d=5*p+m;e=4*p+m
    P=(alpha*z+1)*(beta*z+1)*(S*z-1)
    h=(Z*((P+1)//(z*z))-9)//11;r=d*h+e
    return d,core,r
def verify(sign):
    d,(a,Pr,b,c),r=inputs(sign)
    ell=4;t=2;kap=5;wbase=6;K=1000;Kp=1000
    ar=Pr-1;PA=a*Pr;M=PA*b*c;G0=a-1+ar+b-1;G=G0+c-1;D=d+G
    h,e=divmod(r,d);room=d*M-r*D;sig=-room;s=abs(sig);q=M-D*h-e;g=G-q;p=d-e;m=e-ell*p;u=q-ell*g;n=p-t*m
    C=[];ops={"==":operator.eq,">=":operator.ge,">":operator.gt,"<=":operator.le,"<":operator.lt}
    def R(name,lhs,op,rhs):C.append({"predicate":name,"lhs":lhs,"op":op,"rhs":rhs,"pass":ops[op](lhs,rhs)})
    R("true room positive magnitude",s,">=",1);R("true room less than D",s,"<",D);R("room sign",sig*sign,">",0)
    R("exact packet",m*kap,"==",n*u+sig);R("exact g",g,"==",t*u+kap)
    R("exact actual labels",d*h+e,"==",r);R("d",(ell+1)*p+m,"==",d);R("e",ell*p+m,"==",e)
    R("n enough marked spares",n,">=",s);R("h positive",h,">",0);R("m positive",m,">",0)
    B,rem=divmod(c-1,wbase);lo,nh=divmod(h,B);hi=lo+1;wl=wbase+rem
    # Group the B-1 ordinary widths with the final width, h high on first nh blocks.
    group={}
    for wi,hj,nn in [(wbase,hi,nh),(wbase,lo,B-1-nh),(wl,lo,1)]:
        if nn:group[wi,hj]=group.get((wi,hj),0)+nn
    assert all(v>0 for v in group.values()) and nh<B
    LE=sum((wi-ell-1)*k for (wi,hj),k in group.items())
    repair=sum((t*(wi-ell-1)-1)*k for (wi,hj),k in group.items())
    q0=q-sum((wi-1)*k for (wi,hj),k in group.items());g0=G0-q0;c0=u-LE;H0=h+q0;s0=PA*b-H0
    S=lambda wi,hj:wi*PA*b-(G0-1)*hj-wi*h-(wi-1)
    R("E block count",B,">=",6);R("actual width partition",1+sum(wi*k for (wi,hj),k in group.items()),"==",c)
    R("balanced ordinary total",sum(hj*k for (wi,hj),k in group.items()),"==",h)
    R("radial total",s0+sum(S(wi,hj)*k for (wi,hj),k in group.items()),"==",r)
    R("min E widths",min(wi for wi,hj in group),">=",max(4,ell+2,4))
    R("c0 positive",c0,">",0);R("q0 positive",q0,">",0);R("g0",g0,">=",2)
    R("c0 path exact",c0,"==",(ell+1)*q0-ell*G0);R("g0 residual exact",g0,"==",t*c0+repair+kap)
    R("dense capacity",t*c0,">=",u-kap)
    for i in range(1,ell+1):
        leftq=(ell-i+1)*g0;R(f"path{i} left",leftq,">=",2);R(f"path{i} right",G0-leftq,">=",2)
    L,r0=divmod(u,kap)
    if sig>0:
        main=min(n*L,m-s);reduction=n*L-main;left=m-main;tail=n*r0+kap*reduction
        R("main donor outside",main,">=",1);R("reserves all contained",left,">=",s);R("reductions <= spares",reduction,"<=",n)
        R("tail restricted modes",tail,"==",kap*left-s)
    else:
        reduction=s if r0==0 else 0;main=n*L-reduction;left=m-main;tail=n*r0+kap*reduction
        R("main nonnegative",main,">=",0);R("tail includes new point",tail,"==",kap*left+s)
    R("leftover <= n",left,"<=",n);R("leftover nonnegative",left,">=",0);R("exact donor allocation",main+left,"==",m)
    R("tail actual F distinct",c0,">=",tail)
    la=(min(c0,u-kap),u-kap-min(c0,u-kap))
    R("dense annihilator partition",sum(la),"==",u-kap);R("dense each fits",max(la),"<=",c0)
    R("min L alpha",min(u-x for x in la),">",K)
    R("MAIN FIRST B-null",K*B,">=",u+b+ar+K);R("LEFTOVER FIRST B-null",K*B,">=",b+ar+K)
    bc=tuple((B+2-i)//3 for i in range(3))
    R("reserve target groups",sum(bc),"==",B);R("gamma bridges",Kp*min(bc),">=",c0)
    bstar=wl-ell-1;repair_max=t*bstar-1;Fmax=(c0+B-1)//B
    hmax=max(hj for wi,hj in group);hmin=min(hj for wi,hj in group)
    layouts={}
    for name in ("MAIN","LEFTOVER"):
        if name=="MAIN":
            DS=1;paths=t+1;occ=repair+LE+c0+sum(c0-x for x in la);maxgroup=repair_max+bstar
            NX=repair+LE;NN=2*NX;extra_rows=0;sum_roles=repair+LE+c0;rolemax=repair_max+bstar+Fmax
            R("main occupied exact g0",occ,"==",g0)
        else:
            DS=left;paths=DS*t+n;extra=int(sig>0);occ=repair+(t+1)*c0+extra;maxgroup=max(repair_max,extra)
            NX=DS*repair+(s+1 if extra else 0);NN=(DS+1)*repair+(s+1 if extra else 0)
            extra_rows=s+1 if extra else 0;sum_roles=repair+kap;rolemax=repair_max+kap
        slots=DS+(ell+1)*paths;centers=DS+ell*paths
        safe=b-occ;xs=a-3-DS;X=xs*Pr;rowfree=a-3-centers-2*DS-1-extra_rows
        fill=(K+Kp)*B;stars=centers*G0-centers*(centers-1);forced=stars+3*c0+B+fill
        R(name+" safe centers",safe,">=",centers);R(name+" actual distinct rows",rowfree,">=",0)
        R(name+" actual safe rectangle",rowfree*Pr*(safe-centers),">=",fill)
        R(name+" C0 retained capacity",H0,">=",forced);R(name+" C0 completion",X*b-NX-centers,">=",H0)
        R(name+" named neutral and center",s0,">=",NN+centers)
        R(name+" reserve bridge greedy",Kp*(B-max(bc))-2*c0,">=",3*(centers+c0))
        pre=B+Kp*B+max(K*B,sum_roles)
        R(name+" normal single group Hall",h-pre-hmax,">=",PA*maxgroup)
        R(name+" own role fit",hmin-1,">=",Kp+max(K,rolemax))
        color=(X*safe+max(a,Pr,b)-1)//max(a,Pr,b)
        R(name+" Hamming roster",color,">=",hmax-1);R(name+" same-rest pair",color,">",Pr)
        R(name+" special B outside safe",safe,"<=",b-1);R(name+" support2",hmin-1,">=",2)
        for (wi,hj),nn in group.items():
            free=X*safe-(hj+1)*(G0+1);simple=((slots-1)*hj+wi-1)//wi
            nres=3*Pr*wi*b-3*hj-(wi-1)
            R(name+f" w{wi} h{hj} simple",free,">=",simple)
            R(name+f" w{wi} h{hj} aux",free-simple,">=",h-hj)
            R(name+f" w{wi} h{hj} reserve row",wi*b-safe-1-(wi-1),">=",0)
            R(name+f" w{wi} h{hj} reserve aggregate",nres,">=",0)
            R(name+f" w{wi} h{hj} nonreserve",S(wi,hj)-slots*hj-nres,">=",0)
        layouts[name]={"DS":DS,"slots":slots,"centers":centers,"safe":safe,"Kx":xs,"NneutralX":NX,"named":NN,"extra_rows_conservative":extra_rows,
         "H0":H0,"forced":forced,"star":stars,"B_occupied":occ,"color_lower":color,"ordinary_label_margin":h-pre-hmax-PA*maxgroup}
    assert all(x["pass"] for x in C),[x for x in C if not x["pass"]]
    return {"input":{"d":d,"a":a,"rest":Pr,"b":b,"c":c,"r":r},"derived":{"D":D,"room":room,"sigma":sig,"u":u,"n":n,"m":m,"s":s,"h":h,"B":B,"groups":[[wi,hj,k] for (wi,hj),k in group.items()],"MAIN donors":main,"leftover donors":left,"tail rows":tail,"c0":c0,"G0":G0,"PA":PA},
      "layouts":layouts,"checks":C}
print(json.dumps([verify(1),verify(-1)],indent=2))

--- END EXACT verify_order5_finite_grouped.py ---
