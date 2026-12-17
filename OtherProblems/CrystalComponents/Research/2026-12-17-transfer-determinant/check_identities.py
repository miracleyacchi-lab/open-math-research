from math import gcd
count = 0
for k in range(7, 240, 2):
    for l in range(k+2, 300, 2):
        B = l*(l+1); C = k*(k+1); z = gcd(B,C)
        for d0 in (1,2,3,5,9,21,35):
            p,q = d0*B//z,d0*C//z
            assert p*k*(k+1)==q*l*(l+1)
            D=gcd(k,l);u,v=k//D,l//D
            g,h=gcd(p,v),gcd(q,u);a,b=u//h,v//g
            d=gcd(p,q);H=gcd(k+1,l+1)//2
            e=gcd(p//g,q//h);P,Q=p//(g*e),q//(h*e)
            ra,rb=gcd(k,l+1),gcd(l,k+1);R=ra*rb
            J=4*H*H*P*Q-D*D*g*h
            assert R==gcd(k+l+1,k*l)
            assert a==ra//gcd(d,ra) and b==rb//gcd(d,rb)
            assert a*b==R//gcd(d,R) and e==d//gcd(d,R)
            assert k+1==2*H*b*Q and l+1==2*H*a*P
            assert J>0 and J*a*b==k+l+1
            assert J*a==2*H*Q+D*g and J*b==2*H*P+D*h
            assert gcd(J,2*H)==1 and gcd(J,D)==1
            assert (v-u)%(2*H)==0 and (p-q)%(e*J)==0
            assert J==(k+l+1)//R*gcd(d,R)
            assert (p-q)//d==((v-u)//(2*H))*((k+l+1)//R)
            count+=1
print('synthetic balanced identity checks:',count,'PASS')
assert 9*40**7 <57**7 and 64**5>18**7 and 9**7>2*8**7
print('exact constants PASS')
