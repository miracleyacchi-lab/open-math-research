#include "range.hh"
set<tuple<I,I,I>> dp,late;
I T[14]={};
int gate(I a,I b,I x,I z,I k){
 I l=a+b-2,h=a*b*l,u=a*b-h/(x+l),v=a*b-h/(z+l),m=u/a,M=v/a,d=2*m-b,D=2*M-b,t=z-l;
 I S=((x==z?v*(l+z)-a*b*z:l+z-1)/a)+1,A=((a-1)*(2*b+t+a-4)+4*a)/a;
 if(k==0)return D<14||u>13070||(10*a<=b&&2*l<x+6);
 if(k<=2){
 if(d<4)return 0;
 I w=(k==1?0:(d-1)/a),g=(A+(w?D-1:0))/d,cash=u-(M+1)-g-1-S-b-D-2;
 return (D+2<b-M-1||6*v+3*a<4*a*b)&&b+D+2<=x&&g+4<=d&&2*(D+2)+g<=m+w&&(a-3)*(b-m)+D+2<=cash&&M+1+(g+1)*(z-b-d)<=cash&&D+1+g*max(0LL,b-m-d-1)+b-m-1<=cash;
 }
 if(k==3){
 I q=2*u/a-b,K=2*v/a-b+1;
 return q>=1&&7*K+4<=m&&3*K+1<=x-b&&2*b+t+a<=3*m*q&&v-b-q<=(b-M-1)*(x-b-K)&&4*(M+1)+(z-b-q-1)*K+S<=u-b-K;
 }
 if(k==4)return d>=2&&b>=120&&100*t<=43*b&&3*(D+2)<=m&&4*D*max(z-b-d,D+2)+M+2*(2*b+t+a)+2<=2*d*m;
 if(k==5)return (a*b-u)%a==0||(a*b-u)%b==0||min((a-1)*(b-1)-1,u*l/(a*b-u))!=x;
 if(k==6)return test(a,b,x,u);
 if(k==7)return dp.count({a,b,x});
 if(k==8)return late.count({a,b,x});
 return 0;
}
int main(){
 ifstream f("drows");I a,b,c,r,k,y,e,d,s,l;while(f>>a>>b>>c>>r>>k){dp.insert({a,b,c});for(I i=0;i<a;i++)f>>y;}
 ifstream g("late");while(g>>a>>b>>c>>r>>l>>e>>d>>s)late.insert({a,b,c});
 ofstream out("lrows"); I maxn=0,sum=0;
 for(a=25;a<=47;a++)for(b=4*a;b<440;b++){
 vector<array<I,4>> A;
 I top=upper(a,b,A),x=a+b-2+28,n=0;
 out<<a<<" "<<b<<" "<<top;
 while(x<=top){
 I z=x-1,k=-1;
 for(I i=0;i<=4;i++){
 if(!gate(a,b,x,x,i))continue;
 I lo=x,hi=top+1;
 while(hi>lo+1){
 I y=(lo+hi)/2;if(gate(a,b,x,y,i))lo=y;else hi=y;
 }
 if(lo>z)z=lo,k=i;
 }
 if(k==-1)for(I i=5;i<=8;i++)if(gate(a,b,x,x,i)){k=i;z=x;break;}
 if(k==-1){cerr<<"fail "<<a<<" "<<b<<" "<<x<<"\n";return 1;}
 T[k]++;out<<" "<<k<<" "<<z;n++;x=z+1;
 }
 maxn=max(n,maxn);sum+=n;out<<"\n";
 }
 for(auto x:T)cout<<x<<" ";cout<<maxn<<" "<<sum<<"\n";
}
