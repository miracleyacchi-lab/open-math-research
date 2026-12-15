from check import route
for t in (21,24,40,64):
    d=t*(t-7)
    done=False
    for a in range(2*t+1,3*t):
        for b in range(max(a,d+2*t+3-a),max(a,d+2*t+3-a)+2*t*t):
            L=a+b-2;E=t*(L-t+1)+d
            lo=max(b+1,a*b*L//(E+1)-L+1);hi=min((a-1)*(b-1)-1,a*b*L//E-L)
            if lo<=hi and lo!=L and d<=L-2*t-1:
                c=lo
                route(a,b,c,t,d,23,full=True)
                print("canonical upper residual example",a,b,c,t,d,"L",L,"u",(t*c-(a*b-E))//(t-1),"PASS",flush=True)
                done=True;break
        if done:break
    assert done
