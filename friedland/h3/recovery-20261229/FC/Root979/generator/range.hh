#include "core.hh"
int rangePay(I a,I b,I x,I y,I j){
 I l=a+b-2,c=a*b*l/(y+1)+1-l,d=(y+j)/b+1,n=b-1,m=a-j-1;
 if(j<2||j+1>=a||d!=(x+j)/b+1||10*j+15>2*l||y+j+2>a*b-y||y>(j+1)*(l-j)||l*l>(j*l-y)*(c-l)||l*l>(x-l)*(c-l)||2*y*y>(j+1)*(y-l)*(2*l-2*j-3)||max(0LL,5*y-25*l)*y*(2*j-1)>32*(c*(x-l)-x*l)*l)return 0;
 if(feas(a,b,x,j))return 1;
 if(j+1>d)return 0;
 I z=(x+(j+1)-d-n*j)/m,p=(j*j+n-1)/n,H=n-(d-1)*max(0LL,j-z)-j;
 I amt=n*(d-(j+1))+j*j;
 if(p<=j&&d-j+d-(j+1)+p<=m&&amt<=m*H)return 2;
 I D=(z+1)*m-(x+(j+1)-d-n*j);
 if(p+1<=j&&D<=n&&d-j+1+d-(j+1)+p+d-1<=m&&amt+(d-1)*D<=m*(n-(d-1)*max(0LL,j-z-1)-j))return 3;
 return 0;
}
int upper(I a,I b,vector<array<I,4>>&A){
 I l=a+b-2,x=3*b+1,V=a*b*l;
 while(x<=a*b/2){
 I c=V/x-l,t=V/(l+c),z=x-1,k=0,Q=0;
 if(x<t){A.push_back({x,t-1,0,0});x=t;continue;}
 for(I j=x/l;j<=min(a-2,x/l+7);j++){
 if(!rangePay(a,b,x,x,j))continue;
 I lo=x,hi=x+b;
 while(hi>lo+1){
 I y=(lo+hi)/2;
 if(rangePay(a,b,x,y,j))lo=y;else hi=y;
 }
 if(lo>z)z=lo,k=j,Q=rangePay(a,b,x,z,j);
 }
 if(z<x)break;
 A.push_back({x,z,k,Q});x=z+1;
 }
 return V/x-l;
}
