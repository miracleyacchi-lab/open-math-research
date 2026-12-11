#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <cstdlib>
#include <cstdint>
using namespace std;
int main(int argc,char**argv){
 const int W=argc>1?atoi(argv[1]):10000, B=argc>2?atoi(argv[2]):100000;
 vector<bool> prime(B+1,true);prime[0]=prime[1]=false;
 for(int i=2;i<=B/i;i++)if(prime[i])for(int j=i*i;j<=B;j+=i)prime[j]=false;
 vector<int> ps;for(int i=2;i<=B;i++)if(prime[i])ps.push_back(i);
 vector<bool> killed(W/2+1,false);long long small=0;
 for(int r:ps){if(r==2||r==5)continue;uint64_t z=1;
  for(int k=1;k<=W/2;k++){z=z*25%r;if((2*z)%r==1){
   bool eq=false;if(k<=8){mpz_class p;mpz_ui_pow_ui(p.get_mpz_t(),25,k);p=2*p-1;eq=(p==r);}if(!eq)killed[k]=true;
  }}
 }
 long long candidates=0,ferm=0,order=0;mpz_class p,E,y,base=5,pminus;
 for(int k=1;k<=W/2;k++){if(killed[k]){++small;continue;}++candidates;
  mpz_ui_pow_ui(p.get_mpz_t(),25,k);p=2*p-1;pminus=p-1;
  E=pminus;while(mpz_even_p(E.get_mpz_t()))E>>=1;
  // For odd source exponents, all mixed leaves must have odd order of 2.
  mpz_class a=2;mpz_powm(y.get_mpz_t(),a.get_mpz_t(),E.get_mpz_t(),p.get_mpz_t());
  if(y!=1){++ferm;continue;}
  for(int q:ps)if(q==3||q%6==5||q==7||q==13||q==19||q==31||q==37||q==11497||q==18013||q==11071){while(mpz_divisible_ui_p(E.get_mpz_t(),q))mpz_divexact_ui(E.get_mpz_t(),E.get_mpz_t(),q);}
  mpz_powm(y.get_mpz_t(),base.get_mpz_t(),E.get_mpz_t(),p.get_mpz_t());
  if(y!=pminus){++order;continue;}
  cout<<"SURVIVE "<<2*k<<" bits "<<mpz_sizeinbase(p.get_mpz_t(),2)<<'\n'<<flush;
 }
 cout<<"W="<<W<<" B="<<B<<" small="<<small<<" candidates="<<candidates<<" odd_order2_reject="<<ferm<<" order5_reject="<<order<<" survivors="<<(candidates-ferm-order)<<'\n';
}
