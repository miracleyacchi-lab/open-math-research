// Generate an untrusted right inverse; Python tests each product, and the
// Lean kernel independently checks the actual projected tangent rows.
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
using Byte=uint8_t;
int main(int argc, char** argv) {
 if(argc!=3) return 2;
 int rows=stoi(argv[1]),cols=stoi(argv[2]);
 if(rows<=0 || cols<rows || cols>4096)return 2;
 vector<vector<Byte>> M(rows,vector<Byte>(rows+cols));
 for(int r=0;r<rows;r++){
  if(!cin.read(reinterpret_cast<char*>(M[r].data()),cols))return 3;
  for(int j=0;j<cols;j++)if(M[r][j]>=5)return 4;
  M[r][cols+r]=1;
 }
 int d=0;vector<int> piv(cols,-1);
 constexpr Byte inv[5]={0,1,3,2,4};
 for(int c=0;c<cols&&d<rows;c++){
  int p=d;while(p<rows&&!M[p][c])p++;
  if(p>=rows)continue;
  swap(M[p],M[d]);Byte* __restrict__ s=M[d].data();
  unsigned z=inv[s[c]];
  for(int j=c;j<cols+rows;j++)s[j]=(z*s[j])%5;
  for(int k=0;k<rows;k++)if(k!=d&&M[k][c]){
   Byte* __restrict__ t=M[k].data();
   unsigned f=5-t[c];t[c]=0;
   for(int j=c+1;j<cols+rows;j++)t[j]=(t[j]+f*s[j])%5;
  }
  piv[c]=d++;
 }
 if(d!=rows)return 5;
 vector<Byte> zero(rows);
 for(int s:piv){
  auto t=(s<0?zero.data():M[s].data()+cols);
  cout.write(reinterpret_cast<char*>(t),rows);
 }
 return cout?0:6;
}
