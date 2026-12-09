from collections import Counter
from check import params,gate as shift_gate
from transfer import gate as transfer_gate
from arithmetic import previous
C=Counter();examples=[];perf=[]
for b in range(5,301):
    for c in range(b+1,2*b-2):
        r,*_=params(b,c);g=shift_gate(b,c);p=previous(b,c)[0];old=p or bool(g and g[1]);h=transfer_gate(b,c);new=old or bool(h and h[0]);perfect=r*(b+c+1)==3*b*c
        C.update(formats=1,old_union=old,new_union=new,added=new and not old,perfect=perfect,perfect_old=old and perfect,perfect_new=new and perfect)
        if new and not old:
            C['added_floor_'+str(h[1][0])]+=1
            if len(examples)<12:examples.append((b,c,r,h[1]))
            if perfect:perf.append((b,c,r))
print('comparison',dict(C));print('first additions',examples);print('perfect additions',perf)
n=0
for d in range(1,101):
    for m in range(1,101):
        L=6*d+7;A=(L-2)*m+3*d+1;b=4*(d+1)*A;c=L*(4*(d+1)*m+2*d+1);r=L*A
        assert 5<=b<c<2*(b-1) and r*(b+c+1)==3*b*c and params(b,c)[0]==r
        ok,info=transfer_gate(b,c);assert ok and info==(d,A,A,L*(m+1),L*m,A*L*(m+1),A*L*m)
        assert not shift_gate(b,c)[1]
        n+=1
print('perfect two-parameter arithmetic controls',n)
