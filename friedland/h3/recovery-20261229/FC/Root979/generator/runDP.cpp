#include "range.hh"
int main(){
 I tc[11]={};ofstream out("drows"),late("late");
 for(I a=25;a<=47;a++)for(I b=4*a;b<440;b++){
 I l=a+b-2;vector<array<I,4>> A;
 I top=upper(a,b,A);
 for(I c=l+28;c<=top;c++){
 I e=a*b*l/(l+c),r=a*b-e,m=r/a,D=2*m-b,Y[50];
 if(D<14||r>13070||(10*a<=b&&c+6>2*l)||e%a==0||e%b==0||c!=r*l/e)continue;
 if(center(a,b,c,r,l)||free48(a,b,c,r,l)||ready(a,b,c,r,l)||test(a,b,c,r))continue;
 I k=anyDP(a,b,c,r,Y);
 if(!k){late<<a<<" "<<b<<" "<<c<<" "<<r<<" "<<l<<" "<<e<<" "<<D<<" "<<e/l<<"\n";continue;}
 out<<a<<" "<<b<<" "<<c<<" "<<r<<" "<<k;
 for(I i=0;i<a;i++)out<<" "<<Y[i];out<<"\n";
 }
 }
}
