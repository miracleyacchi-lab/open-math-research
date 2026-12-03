#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <cassert>
#include <algorithm>
using U=uint64_t;
struct Check {
 U D, limit, nodes=0, ends=0, longest=0;
 bool bad(U x) const {
    U m=x%5; return (x&1)==0 && x%3!=((m==1||m==4)?1:2);
 }
 U next(U x) const {return x>=D-x?x-(D-x):x+x;}
 // State is the arithmetic progression of CURRENT residues, not initial
 // residue intervals or bit-prefix masks. Difference is divisible by 30,
 // so all entries have the same bad predicate.
 void verify(U first,U step,U count,U age){
   if(!count)return;
   ++nodes;
   assert(first>0&&first+(count-1)*step<D&&first%5);
   if(bad(first))return;
   // A live state has age previously checked nonbad steps, plus current.
   assert(age+1<limit);
   if(count<=24){
     for(U j=0;j<count;j++){
       U y=first+j*step,len=age;
       while(!bad(y)){assert(++len<limit);y=next(y);}
       longest=std::max(longest,len);++ends;
     }
     return;
   }
   U middle=(D+1)/2;
   U left=first>=middle?0:std::min(count,(middle-first+step-1)/step);
   if(left)verify(2*first,2*step,left,age+1);
   if(left<count)verify(2*(first+left*step)-D,2*step,count-left,age+1);
 }
 void run(int T,U witness){
   for(U x=1;x<=30&&x<D;x++)if(x%5)verify(x,30,1+(D-1-x)/30,0);
   U n=0,y=witness;
   while(!bad(y)){++n;y=next(y);assert(n<limit);}
   assert(n+1==limit && longest+1==limit);
   std::cout<<T<<' '<<D<<' '<<limit<<' '<<longest<<' '<<nodes<<' '<<ends<<std::endl;
 }
};
int main(){int t;U D,g,x,visits,checked;while(std::cin>>t>>D>>g>>x>>visits>>checked){U d=1;for(int i=0;i<t;i++)d*=5;assert(d==D&&x>0&&x<D&&x%5);Check c{D,g};c.run(t,x);}}
