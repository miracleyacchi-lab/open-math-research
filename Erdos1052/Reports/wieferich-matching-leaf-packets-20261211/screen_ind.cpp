#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <cstdlib>
#include <algorithm>
using namespace std;
int main(int argc,char**argv){
 const int W=argc>1?atoi(argv[1]):3000,B=argc>2?atoi(argv[2]):100000;
 vector<int> ps;
 for(int n=2;n<=B;n++){
  bool p=true;for(int r:ps){if(r>n/r)break;if(n%r==0){p=false;break;}}if(p)ps.push_back(n);
 }
 int small=0,retained=0,excluded=0;
 mpz_class P=1,E,z,five=5;
 for(int w=2;w<=W;w+=2){
  P*=25;mpz_class p=2*P-1;
  bool composite=false;
  for(int r:ps){if(mpz_divisible_ui_p(p.get_mpz_t(),r)&&p!=r){composite=true;break;}}
  if(composite){++small;continue;}
  ++retained;E=p-1;
  for(int r:ps)if(r==2||r==3||r%6==5||r==7||r==13||r==19||r==31||r==37||r==11497||r==18013||r==11071){
   mpz_class R=r;mpz_remove(E.get_mpz_t(),E.get_mpz_t(),R.get_mpz_t());
  }
  mpz_powm(z.get_mpz_t(),five.get_mpz_t(),E.get_mpz_t(),p.get_mpz_t());
  if(z!=p-1){++excluded;continue;}
  cout<<"SURVIVE "<<w<<"\n";
 }
 cout<<"W="<<W<<" B="<<B<<" small="<<small<<" candidates="<<retained<<" order5_reject="<<excluded<<" survivors="<<(retained-excluded)<<"\n";
 return retained==excluded?0:1;
}
