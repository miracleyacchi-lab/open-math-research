from gate import params,gate
for m in range(1,10001):
 b=119*m+34;c=170*m+50;r=210*m+60
 assert 5<=b<c<2*(b-1) and params(b,c)[0]==r and r*(b+c+1)==3*b*c
 ok,(d,h,H,j,J,K,C,R)=gate(b,c)
 assert ok and d==0 and (h,H,j,J)==(28*m+8,35*m+10,40*m+10,50*m+20) and R==C and K-R==r and K-h*j>r
print('family controls 10000')
