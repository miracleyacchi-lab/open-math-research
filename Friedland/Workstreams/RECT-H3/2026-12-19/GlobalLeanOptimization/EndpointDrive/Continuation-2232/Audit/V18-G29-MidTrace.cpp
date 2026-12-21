#include<bits/stdc++.h>
using namespace std;
using I=long long;
const int Z=500;
int a,b,c,t,L,R,sg,m,h,D,mn,mx,km,kp,dl,dm,sig,n0,n1,bound;
int M[Z],K[Z],d[Z],l[Z],N[Z],X[Z],S[Z],s[Z],C[Z],p[Z],q[Z],r[Z],e[Z];
int w(int i){return i>=a?i-a:i<0?i+a:i;}
int up(int i,int j){return (i+j-1)/j;}
bool mass(){
 int g=bound/D;
 if(g+4>D||dm>=km||m-g-1<mx||m-g-1<2*dm||g+1>dl+1)return false;
 int u=n0-(m+1)-g-1-sig;
 return u>=(a-3)*kp&&u>=(dm-1)+g*(kp-dl-1)+kp-1;
}
bool mix(){
 int z=up(m+2*bound+2,4*D);
 int low=m/2-z-1,high=m-m/2+z+1;
 return 3*(D+2)<=m&&mx<=low&&high<=km&&mn>=dm+6&&n0-sig>=2*(m+1)&&(low-dm)*mn>=high+2*(dm+1);
}
bool hall(){
 int f=4,n=(m-f+1)/(dm+1);
 return km*mn>=n1&&n>=3&&n*mn>=m+1&&4*(m+1)+(mx-1)*dm<=n0-sig&&bound<=3*m*dl;
}
void init(){
 for(int i=0;i<a;i++){M[i]=(i+1)*R/a-i*R/a;K[i]=b-M[i];}
 for(int i=0;i<a;i++){
 d[i]=M[i]-K[w(i+1)];S[i]=M[i]*d[i];l[i]=c-M[i]-M[w(i-1)];N[i]=R-c+l[i];
 s[i]=(i+1)*sg/a-i*sg/a;X[i]=K[i]*l[i]-N[i]+s[i];}
}
bool rep(int k,int off){
 for(int i=0;i<a;i++){
 int y=C[i]+off,g=w(i+k),G=w(i+k+1);
 if(y<0||d[i]>=min(K[g],K[G]))return false;
 q[i]=y/d[i];r[i]=y%d[i];e[i]=r[i]!=0;p[i]=M[i]-q[i]-e[i];
 if(p[i]<max(kp,K[g]+3))return false;
 if(e[i]&&p[i]<2*d[i]-r[i])return false;
 }
 for(int i=0;i<a;i++){
 int j=w(i-1),g=w(i+k),n=d[i]+1,P=p[i]+e[i],U=l[g]-q[j]-e[j],A=N[g]-P-q[j]-e[j]-s[g],B=K[g]-p[j]+d[j]-r[j];
 if(e[j]&&B>0&&(p[j]<2*d[j]||B>n||p[i]<l[g]))return false;
 if(A<(a-3)*K[g]||K[g]*U<P*n)return false;
 }
 return true;
}
bool hall2(int f,int k){
 for(int i=0;i<a;i++){
 int n=(M[i]-f+1)/(d[i]+1);
 if(d[i]<1||X[i]<0||n<f-1||n*mn<M[i])return false;
 int sum=0,cap=0;
 for(int j=0;j<f;j++){int u=w(i-k-j);sum+=M[u];cap=max(cap,d[u]);}
 if(sum+(l[i]-1)*cap>N[i]-s[i])return false;
 }
 for(int i=0;i<a;i++){int bal=0;
 for(int j=1;j<f;j++)bal+=S[w(i-j)];
 for(int j=0;j<a-f;j++){bal+=S[w(i+j)]-X[w(w(i+j)+k)];if(bal<0)return false;}}
 return true;
}
int check(){
 if(2*b>I(a*t-1)*(2*a-4+t))return 1;
 int E=I(a)*b*L/(2*L+t),j=E/L;
 if(j>=4&&(j*L==E||E>=(j+1)*(L-j)))return 2;
 R=a*b-E;if(2*R%a==0||2*R%b==0)return 3;
 m=R/a;h=R%a;D=2*m-b;dl=D+2*h/a;dm=D+up(2*h,a);kp=b-m;km=kp-(h>0);
 sg=I(a)*b*L-I(E)*(2*L+t);sig=up(sg,a);
 mn=c-b-dm;mx=c-b-dl;n0=R-b-dm;n1=R-b-dl;bound=2*b+t+a;
 if(dl>=1&&hall())return 4;
 if(dl>=2&&D>=1){if(mix())return 5;if(mass())return 6;}
 init();
 if(dl>=2&&D>=1&&dm<=kp){
 for(int k=2;k<=a-3;k++){
 int v=0,low=0,high=INT_MAX;
 for(int i=0;i<a;i++){v+=S[i]-X[w(i+k)];C[i]=v;low=max(low,-v);high=min(high,S[i]-v);}
 if(high<low)continue;
 for(int o=0;o<=min(D+5,high-low);o++)if(rep(k,low+o))return 7;
 }}
 for(int f=2;f<=min(6,a-2);f++)for(int k=2;k<=min(6,a-f);k++)if(hall2(f,k))return 8;
 return 0;
}
int main(){
 a=25;b=47;c=75;t=5;L=70;
 int id=check();
 int E0=I(a)*b*L/(L+c), j0=E0/L;
 assert(id==2 && E0==567 && j0==8);
 cout<<"early return 2 / Theorem 8.18; E="<<E0<<" R="<<(a*b-E0)<<" j="<<j0<<" Y="<<(E0-j0*L)<<" f(j+1)="<<((j0+1)*(L-j0))<<'\n';
 if (id<=3) return 0;
 cout<<"id="<<id<<" R="<<R<<" m="<<m<<" h="<<h<<" D="<<D<<" dl="<<dl<<" dm="<<dm<<" km="<<km<<" kp="<<kp<<" sig="<<sig<<" mn="<<mn<<" mx="<<mx<<" n0="<<n0<<" n1="<<n1<<" bound="<<bound<<'\n';
 if(id==7){for(int k=2;k<=a-3;k++){int v=0,low=0,high=INT_MAX;for(int i=0;i<a;i++){v+=S[i]-X[w(i+k)];C[i]=v;low=max(low,-v);high=min(high,S[i]-v);}
 for(int o=0;o<=min(D+5,high-low);o++)if(rep(k,low+o)){cout<<"k="<<k<<" v0="<<low+o<<" interval=["<<low<<","<<high<<"]"<<'\n';return 0;}}}
 if(id==8){for(int f=2;f<=min(6,a-2);f++)for(int k=2;k<=min(6,a-f);k++)if(hall2(f,k)){cout<<"f="<<f<<" k="<<k<<'\n';return 0;}}
}
