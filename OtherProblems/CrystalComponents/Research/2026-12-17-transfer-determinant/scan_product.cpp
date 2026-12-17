#include <cassert>
#include <cmath>
#include <iostream>
#include <string>
using namespace std;using Z=__int128_t;using ll=long long;
Z icbrt(Z x){Z r=(Z)cbrtl((long double)x);while(r*r*r>x)--r;while((r+1)*(r+1)*(r+1)<=x)++r;return r;}
Z N2(Z p){return p*(2*p-3)*(2*p-2);}
int main(int argc,char**argv){ll M=argc>1?stoll(argv[1]):120;assert(M>=3&&M<=201);Z M6=1;for(int i=0;i<6;i++)M6*=M;ll qs=0,rows=0,hits=0;for(ll q=4;2*Z(q)*q<M6;q++){qs++;Z cap=(Z(q)*q*q*M6-1)/2;Z a=q-1,b=Z(q-1)*(q-2);int j=3;while(true){Z l=2*b-1;if(l>cap/q/(l+1))break;Z n=Z(q)*l*(l+1);rows++;Z p=icbrt(n/4)+1;if(p>q&&p>=5&&N2(p)==n){hits++;cout<<"COLLISION p="<<(ll)p<<" q="<<q<<" j="<<j<<endl;}Z c=(q-2)*b-a+1;a=b;b=c;j++;}}cout<<"M="<<M<<" q_values="<<qs<<" second_rows="<<rows<<" balanced="<<hits<<endl;return hits?1:0;}
