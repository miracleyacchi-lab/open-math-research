from check import run
for m,j,h in [(2,4,0),(2,4,2),(3,5,2),(3,5,3),(4,6,4),(5,7,5)]:
 K=(m+1)*j-1;d=m*j-1;M=K+1;L=m*j+h
 r=run(M,K,d,L,h,6302+m*100+j*10+h)
 assert r is not None and r[1]==r[2]==r[3]==K*L
 print(m,j,h,M,K,d,L,*r,flush=True)
print("PASS 6 exact thin-width family cases")
