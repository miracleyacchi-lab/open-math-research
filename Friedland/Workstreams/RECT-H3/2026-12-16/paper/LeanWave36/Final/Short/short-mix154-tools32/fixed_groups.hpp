struct Layout {
 int a,b,c,K,n,f;
 vector<vector<Coord>> groups;
};
Layout read_layout(){
 Layout o;auto& [a,b,c,K,n,f,groups]=o;
 if(!(cin>>a>>b>>c>>K>>n>>f))throw runtime_error("missing header");
 vector<int> X(a),Y(b),Z(c);
 for(auto* W:{&X,&Y,&Z}) for(int& i:*W)cin>>i;
 vector<Coord> fixed(f);
 for(auto& w:fixed)cin>>w.i>>w.j>>w.k;
 for(int u=0;u<f;u++)for(int v=0;v<u;v++)
  if(fixed[u].i==fixed[v].i||fixed[u].j==fixed[v].j||fixed[u].k==fixed[v].k)
    throw runtime_error("overlapping fixed axis crosses");
 groups.resize(K);
 for(int i=0;i<a;i++)for(int j=0;j<b;j++)for(int k=0;k<c;k++){
  bool isCross=false;
  for(auto w:fixed)
    if((w.i==i)+(w.j==j)+(w.k==k)>=2){isCross=true;break;}
  if(!isCross)groups[(X[i]+Y[j]+Z[k])%K].push_back({i,j,k});
 }
 for(auto& g:groups)if((int)g.size()>n*(a+b+c-2))throw runtime_error("capacity exceeded");
 return o;
}
