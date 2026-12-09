from arithmetic import verify
n=b=0;mx=0;worst=(0,None)
for a in (51,53,55):
    for m in range(a,2*a):
        ok,rows=verify(a,m,details=True)
        assert ok,(a,m,rows)
        n+=1;b+=len(rows)
        for i,k,D,B,G,Gprev in rows:
            if G>mx:mx=G;worst=(G,(a,m,i,D,B))
    print('PASS all near-square widths',a,a,2*a-1)
print('formats',n,'block profiles',b,'max_group',mx,'example',worst)
assert (n,b,mx)==(159,4138,5)
