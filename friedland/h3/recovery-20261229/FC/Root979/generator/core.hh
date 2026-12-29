#include <bits/stdc++.h>
using namespace std;
using I=long long;
bool plain(I a,I b,I e,I j){
 I d=(e+j)/b+1,n=b-1,m=a-j-1;
 return 3*(j-2)<a&&a<=b&&j-1<=d&&d<=j&&j*j<=n*2&&j*j+n*(j-2)<=e&&m*d*j+(d-j+1)*n+(b*j-e)*(d-1)<=n*m;
}
bool flat(I a,I b,I e,I j){
 I d=(e+j)/b+1,n=b-1,m=a-j-1,p=(j*j+n-1)/n,v=d-j,u=v-1+p,room=m-v-u+1,z=(e+j+1-d-n*j)/m;
 return j+1<=d&&d<a&&room>0&&d*max(0LL,j-z)+j+n*u/room+1<=n;
}
bool ticket(I a,I b,I e,I j){
 I d=(e+j)/b+1,n=b-1,m=a-j-1,v=d-j;
 if(j>=d||d+2>a||j*j>2*n)return false;
 for(int t=0;t<=1;t++){
 I N=e+j+1-d+t-n*j,z=N/m,h=N%m,A=n-z-d*(j-z),B=A+d-1;
 if(z>=j||A<0||n*v+max(0LL,j*j-n)>m*A+h*(d-1)||
 (2*v*B+(B+z)*(v+1)>=m*A+h*(d-1)+B-1&&2*v*A+(B+z)*(v+1)>=m*A+B-1))return false;
 }
 return true;
}
bool screen(I l,I e,I c,I j){
 return 2*l>=10*j+15&&2*e*e<=(j+1)*(e-l)*(2*l-2*j-3)&&(5*e-25*l)*e*(2*j-1)<=(__int128)32*(c*(e-l)-e*l)*l;
}
bool fair(I a,I b,I e,I j){
 I d=(e+j)/b+1,n=b-1,m=a-j-1,p=(j*j+n-1)/n,v=d-j,u=v-1+p,z=(e+j+1-d-n*j)/m;
 return j+1<=d&&d<a&&u+v<=m&&p<=j&&n*(v-1)+j*j<=m*(n-d*max(0LL,j-z)-min(z,j));
}
bool plan(I a,I b,I e,I j,int k){
 if(k==0)return fair(a,b,e,j)||flat(a,b,e,j)||plain(a,b,e,j);
 if(k==1)return ticket(a,b,e,j);
 return fair(b,a,e,j)||flat(b,a,e,j)||ticket(b,a,e,j);
}
bool clip(I l,I e,I c,I r,I j){
 for(I w=3;w<2*j;w++){
  I h=w/2;h-=(j+1)%2*(h%2);
  I B=(j+1)*(l-w-j+h),lo=w,hi=min(e,w+j*(w-2));
  for(I t=0;t<=1;t++){
   I X=e+t*c-B,Y=t*(1+r*w)-B*w,D=X*X-4*Y;
   if(D<0){hi=-1;break;}
   I z=sqrt(D);lo=max(lo,(X-z+1)/2);hi=min(hi,(X+z)/2);
  }
  if(lo<=hi)return false;
 }
 return true;
}
bool pair783(I a,I b,I c,I e,I r,I l){
 I s=e/l,y=e%l,v=r-c*s,W=s*(s-1),k=y+W;
 if(2*l<=c && y+s*(s+1)<l && 0<v && 2*v<=c && v*max(0LL,k-l/2)+(c-2*v)*((k+1)/2)<=c*W/2)return 1;
 if(2*c>=3*l && (y==0 || l+11<=W+2*min(s,y) || (l<=y+W+2*s && y+W+3<=(a-2*s-1)*((b-s-1)/(s+1)) && c*y+v*((k+2*s-l)%2)+(c-v)*(k%2)<=v*l)))return 1;
 return 0;
}
bool feas(I a,I b,I e,I j){
 I d=(e+j)/b+1,x=(e+j)%b,y=b-1-x,need=j*d*(a-j-1),pp=0,uu=0,hh=0;
 for(I q=d-1;q<=d;q++){
 I k=q==d?x:y;
 if(!k&&q<d)continue;
 I v=min(a-d,a-1-max(0LL,j+1-q)*(d-1)),p=min({v,q,j}),u=min(v,a-j-1);
 if(v<0)return false;
 pp+=p*k;uu+=u*k;hh+=min(v,p+u)*k;
 }
 return d>=2&&d<=a&&pp>=j*j&&uu>=need&&hh>=j*j+need;
}
bool center(I a,I b,I c,I r,I l){
 I t=c-l,m=r/a,D=2*m-b,s=r*(l+c)-a*b*c,A=((a-1)*(2*b+t+a-4)+4*a)/a,S=s/a+1;
 if(D<1||!(D+2<b-m-1||6*r+3*a<4*a*b)||b+D+2>c)return false;
 for(I w:{0LL,(D-1)/a}){
 I g=(A+(w?D-1:0))/D,v=r-(m+1)-g-1-S-b-D-2;
 if(g+4<=D&&2*(D+2)+g<=m+w&&(a-3)*(b-m)+D+2<=v&&m+1+(g+1)*(c-b-D)<=v&&D+1+g*max(0LL,b-m-D-1)+b-m-1<=v)return true;
 }
 return false;
}
bool free48(I a,I b,I c,I r,I l){
 I t=c-l,m=r/a,d=2*r/a-b,k=d+1,s=r*(l+c)-a*b*c;
 return d>=1&&7*k+4<=m&&3*k+1<=c-b&&2*b+t+a<=3*m*d&&r-b-d<=(b-m-1)*(c-b-k)&&4*(m+1)+(c-b-d-1)*k+s/a+1<=r-b-k;
}
bool ready(I a,I b,I c,I r,I l){
 I t=c-l,m=r/a,D=2*m-b;
 return b>=120&&100*t<=43*b&&3*(D+2)<=m&&4*D*max(c-b-D,D+2)+m+2*(2*b+t+a)+2<=2*D*m;
}
bool sharp(I a,I b,I c,I r,I l){
 I t=c-l,m=r/a,D=2*m-b,s=r*(l+c)-a*b*c;
 if(3*(D+2)>m||t>4*b)return false;
 I x=c-b-(2*r/a-b),y=c-b-((2*r+a-1)/a-b),p=b-(r+a-1)/a,low=0,hi=0;
 auto M=[=](I i){return (i+1)*r/a-i*r/a;};auto dd=[=](I i){return M(i)+M(i+1)-b;};
 for(I i=0;i<a;i++){
  I d=dd(i),u=M(i)*d,z=max({x,(y<=d+4&&d+4<=x)?3*(d+2):0,(y<=d+5&&d+5<=x)?2*(d+3):0});
  I cost=max({1LL,z*d,u+1-(p+1)*d}),room=max(0LL,u-cost),diff=u+r-b-dd(i+1)-(b-M(i+2))*(c-b-dd(i+1))-((i+3)*s/a-(i+2)*s/a);
  low=i?max(cost,low+diff):cost; hi=i?min(room,max(0LL,hi+diff)):room;
 }
 return low<=hi;
}
bool pencil(I a,I b,I c,I r){
 I l=a+b-2,e=a*b-r,n=c/2;
 if(!(c%2))return 2*e<=min(a,r/n)*l;
 I t=max(3LL,(2*e+l-1)/l);t+=!(t%2);if(t>a)return false;
 I u=min(a,r-n*t);
 return (u>=0&&(a-u)*(b-u)<=r-u)||((n-1)*t+3*((e+l-1)/l)<=r&&2*((e+l-1)/l)<=a);
}
bool test(I a,I b,I c,I r){
 const I k=r/c,m=r%c,l=a+b-2,y=max(0LL,a*b-r-l*k), h=max(1LL,m?(c*y+m-1)/m:0LL);
 const I u=max((c-1)*h/(2*c),k+max(0LL,m-1)*h/(2*c))+1, d=min({2*k,k+max(0LL,2*m-c)*h/(2*c),m*h/c});
 return 36<=c&&a<=b&&k>=5&&2*(k+1)<=a&&3*(k+1)+3<=b&&h<=c&&h<=l&&c*y<=m*h&&k*(k-1)+2*d>=2*u+10;
}
bool actual(I a,I b,I c,I r,I k,I *Y,I M[],I d[],I style=0,I shift=0){
 I z[51]={},sig=r*(a+b+c-2)-a*b*c;
 for(int i=0;i<a;i++){
 I g=(i+k)%a,h=(g+a-1)%a;
 if(d[i]>=b-max(M[g],M[(g+1)%a]))return false;
 z[i]=(b-M[g])*(c-b-d[h])-(r-b-d[h])-d[i]*M[i]+(style?((g+1)*sig/a-g*sig/a):0);
 }
 I v=0;
 for(int i=2*a-1;i>=0;i--){v=max(0LL,v+z[i%a]);Y[(i+a-1)%a]=v+shift;if(v+shift>2047)return 0;}
 for(int i=0;i<a;i++){
 I g=(i+k)%a;
 if(Y[i]>d[i]*(M[i]+M[g]-b-3))return 0;
 I q=Y[i]/d[i],t=Y[i]%d[i],p=M[i]-q-(t>0);
 if(t&&2*d[i]-t>p)return 0;
 }
 for(int i=0;i<a;i++){
 I g=(i+k)%a,j=(i+a-1)%a,h=(g+a-1)%a;
 I q=Y[i]/d[i],t=Y[i]%d[i],p=M[i]-q-(t>0);
 I Q=Y[j]/d[j],T=Y[j]%d[j],P=M[j]-Q-(T>0),K=b-M[g],ell=c-b-d[h];
 if(Q+(T>0)>=ell||(M[i]-q)*(d[i]+1)>K*(ell-Q-(T>0)))return 0;
 I de=K*ell-((M[i]-q)*(d[i]+1)-t+Y[j]+Q+(T>0));
 if(T?((a-4)*K+P>de||P+max(0LL,K-max(0LL,P-d[j]+T))*ell>de):(a-3)*K>de)return 0;
 if(de+M[i]-q+Q+(T>0)>r-M[g]-M[h])return 0;
 }
 return 1;
}
int anyDP(I a,I b,I c,I r,I* Y){
 I M[52],d[52];
 for(I i=0;i<a;i++)M[i]=(i+1)*r/a-i*r/a;
 for(I i=0;i<a;i++)d[i]=M[i]+M[(i+1)%a]-b;
 for(I k=2;k+3<=a;k++){
 if(2*k<=a&&a<=2*k+2)continue;
 if(actual(a,b,c,r,k,Y,M,d))return k;
 }
 return 0;
}
