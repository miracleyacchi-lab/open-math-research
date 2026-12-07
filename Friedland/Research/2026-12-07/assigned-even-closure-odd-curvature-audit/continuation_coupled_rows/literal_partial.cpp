#include <algorithm>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;

// Literal three-arm conormal rows. The final k points supply first arms only.
int main(int argc, char **argv) {
  if (argc != 2) return 1;
  ifstream in(argv[1]);
  int a, m, pure, marks, p, expected;
  if (!(in >> a >> m >> pure >> marks >> p >> expected)) return 1;
  const int n = a*m*m;
  vector<vector<int>> matrix;
  auto add_first = [&](const vector<int> &y, const vector<int> &z) {
    for (int i=0; i<a; ++i) {
      vector<int> row(n);
      for (int j=0;j<m;++j) for(int k=0;k<m;++k)
        row[(i*m+j)*m+k] = y[j]*z[k]%p;
      matrix.push_back(move(row));
    }
  };
  for (int point=0;point<pure;++point) {
    vector<int> x(a),y(m),z(m);
    for(auto &v:x) in>>v;
    for(auto &v:y) in>>v;
    for(auto &v:z) in>>v;
    add_first(y,z);
    for(int j=0;j<m;++j) {
      vector<int> row(n);
      for(int i=0;i<a;++i) for(int k=0;k<m;++k)
        row[(i*m+j)*m+k]=x[i]*z[k]%p;
      matrix.push_back(move(row));
    }
    for(int k=0;k<m;++k) {
      vector<int> row(n);
      for(int i=0;i<a;++i) for(int j=0;j<m;++j)
        row[(i*m+j)*m+k]=x[i]*y[j]%p;
      matrix.push_back(move(row));
    }
  }
  for(int point=0;point<marks;++point) {
    vector<int> y(m),z(m);
    for(auto &v:y) in>>v;
    for(auto &v:z) in>>v;
    add_first(y,z);
  }
  if (!in) return 3;
  vector<int> inverse(p); inverse[1]=1;
  for(int j=2;j<p;++j) inverse[j]=p-(p/j)*inverse[p%j]%p;
  int rank=0;
  for(int col=0;col<n && rank<(int)matrix.size();++col) {
    int pivot=rank;
    while(pivot<(int)matrix.size() && !matrix[pivot][col]) ++pivot;
    if(pivot==(int)matrix.size()) continue;
    swap(matrix[pivot],matrix[rank]);
    auto &row=matrix[rank];
    int scale=inverse[row[col]];
    for(int j=col;j<n;++j) row[j]=row[j]*scale%p;
    for(int i=rank+1;i<(int)matrix.size();++i) {
      auto &other=matrix[i];
      if(!other[col]) continue;
      int mult=p-other[col];
      for(int j=col;j<n;++j) other[j]=(other[j]+mult*row[j])%p;
    }
    ++rank;
  }
  cout << "{\"a\":"<<a<<",\"m\":"<<m<<",\"pure\":"<<pure
       <<",\"marks\":"<<marks<<",\"prime\":"<<p<<",\"rows\":"<<matrix.size()
       <<",\"columns\":"<<n<<",\"rank\":"<<rank<<",\"expected\":"<<expected<<"}\n";
  return rank==expected ? 0 : 2;
}
