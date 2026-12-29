#include "range.hh"
int main(){
 I T[10]={},tc[10]={},maxc=0,L=0,all=0;
 ofstream out("hrows"),fail("need");
 for(I a=25;a<=47;a++)for(I b=4*a;b<440;b++){
 I l=a+b-2;vector<array<I,4>> A;
 I top=upper(a,b,A);maxc=max(maxc,100*top/l);L=max(L,(I)A.size());all++;
 out<<a<<" "<<b<<" "<<top;
 for(auto [x,y,j,q]:A){out<<" "<<y<<" "<<j<<" "<<q;T[q]++;}out<<"\n";
 for(I c=l+28;c<=top;c++){
 I e=a*b*l/(l+c),r=a*b-e,m=r/a,D=2*m-b,Y[50];
 if(D<14||r>13070||(10*a<=b&&c+6>2*l)||e%a==0||e%b==0||c!=r*l/e)continue;
 if(center(a,b,c,r,l)){tc[0]++;continue;}
 if(free48(a,b,c,r,l)){tc[1]++;continue;}
 if(ready(a,b,c,r,l)){tc[2]++;continue;}
 if(test(a,b,c,r)){tc[3]++;continue;}
 if(anyDP(a,b,c,r,Y)){tc[4]++;continue;}
 if(sharp(a,b,c,r,l)){tc[5]++;continue;}
 if(pencil(a,b,c,r)||pencil(a,c,b,r)||pencil(b,c,a,r)){tc[6]++;continue;}
 if(rangePay(a,b,e,e,e/l+2)||rangePay(a,b,e,e,e/l+3)||rangePay(a,b,e,e,e/l+1)){tc[7]++;continue;}
 tc[8]++;fail<<a<<" "<<b<<" "<<c<<" "<<r<<" "<<l<<" "<<e<<" "<<D<<" "<<e/l<<"\n";
 }
 }
 cout<<all<<" "<<maxc<<" "<<L<<"\n";for(auto t:T)cout<<t<<" ";cout<<"\n";for(auto t:tc)cout<<t<<" ";cout<<"\n";
}
