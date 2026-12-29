#include "range.hh"
int main(){ I a,b,c,r,l,e,D,s;
while(cin>>a>>b>>c>>r>>l>>e>>D>>s){
 I M[52],d[52],Y[52];
 for(I i=0;i<a;i++)M[i]=(i+1)*r/a-i*r/a;
 for(I i=0;i<a;i++)d[i]=M[i]+M[(i+1)%a]-b;
 bool ok=false;
 cout<<a<<" "<<b<<" "<<c<<" ";
 for(I j=s;j<=s+6;j++){
  if(rangePay(a,b,e,e,j)){cout<<"range"<<j;ok=1;break;}
 }
 if(!ok)for(I j=s;j<=s+6;j++){
  if((j*l-e)*(c-l)>=l*l&&e*e<=(j+1)*l*(e-l)&&e<=(j+1)*(l-j)&&feas(a,b,e,j)){cout<<"classic"<<j;ok=1;break;}
 }
 if(!ok)for(I style=0;style<2&&!ok;style++)for(I k=2;k+3<=a&&!ok;k++)for(I delta=0;delta<2*D;delta++)if(actual(a,b,c,r,k,Y,M,d,style,delta)){
  cout<<"dp"<<k<<" "<<style<<" "<<delta;ok=1;break;
 }
 if(!ok)cout<<"no";
 cout<<" "<<e<<" "<<D<<" "<<(r*l-e*c)<<" "<<r%a<<" "<<gcd(a,r)<<" "<<r/c<<" "<<r%c<<" "<<e%l<<" "<<pair783(a,b,c,e,r,l)<<"\n";
}}
