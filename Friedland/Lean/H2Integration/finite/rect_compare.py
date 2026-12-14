"""Finite comparison of sufficient conditions. Does not test any Jacobian. See integration/RectFrontier.lean."""
def old(b,c):
    if not 5<=b<c<2*(b-1):return {'status':'outside H2'}
    r=(3*b*c+b+c)//(b+c+1)
    s=c-b
    f={'shape':[3,b,c],'r':r,'max_coordinate':6*b*c,'status':'covered'}
    if s==1:
        f['submission_child']=1
    else:
        k=2*r-3*b
        j=3*c-2*r
        q,x=divmod(2*b-r,k)
        p,y=divmod(r-c,j)
        f['submission_child']=1 if q!=p or x*(j-y)<=r else 2 if q==0 else 3
    if b<=12:f['reason']='BinaryExtension.to12'
    elif c==2*b-3:f['reason']='GapBound.last'
    elif c==2*b-4:f['reason']='SlotWidth.penultimate_all'
    elif (2*b-c)**2<=4*r:f['reason']='SlotWidth.upper'
    elif (3*s+1)*(s-1)<4*b+12:f['reason']='GapBound.wide'
    elif s%2==0 and (s+2)*(s-1)<2*b+6:f['reason']='GapBound.wide_even'
    else:
        u,k,R,J=2*b-r,2*r-3*b,r-c,3*c-2*r
        d,x=divmod(u,k)
        e,y=divmod(R,J)
        if d!=e or x*(J-y)<=r or (d==0 and u<k and R<J and u*(J-R)-min(k-u,u)*min(R,J-R)<=r):
            f['reason']='GapBound.by_test'
        else:
            assert d==(b-s)//(3*s) and (3*d+1)*(s+1)+2<=b<=(3*d+4)*(s-1)-3
            assert 4*d+5<=s and (s%2==1 or 6*d+6<=s)
            a,g,u,d0=2*b-r,3*r-5*b,r-c,4*c-3*r
            t=(max(0,a*d0-r)+u-1)//u
            p=(t+a-1)//a
            if min(g,u,d0)>0 and p>=1 and a*(p-1)<=2*g and u*p<=d0 and t<=min(a*p,g) and a*d0<=t*u+r:
                f.update(reason='SlotWidth.by_test',a=a,g=g,u=u,d=d0,k=t,n=p)
                return f
            if g>0:
                p=(g+a-1)//a
                m=min(u,d0//p)
                if d0>=0 and a*(p-1)<=2*g and m*p<=d0 and g<=a*p and a*d0<=g*m+r:
                    f.update(reason='OuterRange.by_test',a=a,g=g,u=u,d=d0,m=m,n=p)
                    return f
                if d0>=0 and a*(p-1)<=2*g:
                    low,extra=divmod(d0,u)
                    short=min(low,p)
                    long=min(low+1,p)
                    rank=min(g,a*short)*(u-extra)+min(g,a*long)*extra
                    if a*d0<=rank+r:
                        f.update(reason='VariableWidth.by_test',a=a,g=g,u=u,d=d0,n=p,rank_bound=rank)
                        return f
            xx=min(a//2,g-a)
            kk=min(u//2,d0-u)
            if xx>=0 and kk>=0 and a*d0<=a*u+2*xx*kk+r:
                f.update(reason='TwinWidth.by_test',a=a,g=g,u=u,d=d0,x=xx,k=kk,rank_bound=a*u+2*xx*kk)
                return f
            f.update(status='pending in Lean',d=d,x=x,y=y,k=k,J=J)
    return f

from math import gcd
def reverse(b,c,r):
    a,g,u,d=2*b-r,3*r-5*b,r-c,4*c-3*r
    return (5*b<3*r and 4*r<7*b and 3*r<4*c and 5*c<4*r and 12*b<=7*r and
            ((d*a<=u*g and a<=g+gcd(a,g)) or (u*g<=d*a and u<=d+gcd(u,d))))

def by_block(b,c,r):
    if not (26*b<15*r and 4*r<7*b):return False
    a,g=2*b-r,3*r-5*b
    def passes(T,p):
        u,d=p-T,4*T-3*p
        return (d<=0 or u<=d or (a-g)*d<=p or
                (d*a<=u*g and a<=g+gcd(a,g)) or (u*g<=d*a and u<=d+gcd(u,d)))
    return passes(b+1,b+a) and passes(c-b-1,2*r-3*b)

def run(M):
    total=before=new=extra=glued=left0=leftp=0
    example=reverse_example=glued_example=None
    for b in range(5,M+1):
        for c in range(b+1,2*(b-1)):
            total+=1
            data=old(b,c)
            if data['status']=='covered':
                before+=1
                continue
            r=data['r']
            if 7*b<=4*r:
                new+=1
                if example is None: example=(b,c,r)
            elif reverse(b,c,r):
                assert data['submission_child']==2
                extra+=1
                if reverse_example is None:reverse_example=(b,c,r)
            elif by_block(b,c,r):
                assert data['submission_child']==2
                glued+=1
                if glued_example is None:glued_example=(b,c,r)
            elif data['submission_child']==2:
                assert 5*b<3*r and 3*r<4*c and 5*c<4*r and r<(7*b-4*r)*(4*c-3*r)
                left0+=1
            else:
                assert data['submission_child']==3
                leftp+=1
    assert total==before+new+extra+glued+left0+leftp
    print('b<=',M,'formats',total,'old tests',before,'additional by upper',new,
          'additional by reverse',extra,'additional by split',glued,'other zero',left0,'other positive',leftp,'first upper (b,c,r)',example,'first reverse',reverse_example,'first split',glued_example)
if __name__=='__main__':
    for M in (100,400,1000):run(M)
