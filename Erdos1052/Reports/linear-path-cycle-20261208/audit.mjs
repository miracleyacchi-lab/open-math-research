// Exact integer regression only; synthetic P,Q are not actual leading truncations.
function audit(){
  const abs=n=>n<0n?-n:n;
  let seed=171208;
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const prod=a=>a.reduce((x,y)=>x*y,1n);
  const val=(a,x)=>a.reduceRight((z,c)=>z*x+c,0n);
  const norm=a=>a.reduce((s,c)=>s+abs(c),0n);
  const ceilLog=(a,b)=>{let k=0,t=1n;while(t<a){t*=b;k++}return k};
  let counts={synthetic_paths:0,stars:0,zero_clusters:0,adjacent_edges:0,nonzero_cycle_witnesses:0,longest_path:0,genuine_paths:0};
  function check(beta,g,h,b,C,P,Q){
    const r=h.length,x=beta**BigInt(g),m=h.map((t,i)=>beta**BigInt(t)*b[i]);
    let M=[1n],H=[0];
    for(let i=0;i<r;i++){M.push(M[i]*m[i]);H.push(H[i]+h[i]);}
    let f=1n;for(let i=r-1;i>=0;i--){f=m[i]*f-1n;if(f<=0n)throw Error("nonpositive");}
    if(val(Q,x)!==C*f||val(P,x)!==C*M[r]||f!==M[r]-M.slice(0,r).reduce((s,t)=>s+t,0n))throw Error("path identity");
    counts.longest_path=Math.max(r,counts.longest_path);
    for(let s=0;s<r;s++){
      const B=prod(b.filter((_,i)=>i!==s)),u=H.slice(0,r).map((v,j)=>j<=s?v:v-H[r]);
      let terms=[];
      const push=(c,k,j)=>{if(c!==0n)terms.push({c,k,j,e:k*g+u[j]})};
      for(let k=0;k<P.length;k++)push(B*P[k],k,0);
      for(let k=0;k<Q.length;k++)push(-B*Q[k],k,0);
      let pref=1n;
      for(let j=0;j<=s;j++){push(-B*C*pref,0,j);if(j<s)pref*=b[j];}
      let tail=1n;
      for(let j=r-1;j>s;j--){tail*=b[j];for(let k=0;k<P.length;k++)push(-(B/tail)*P[k],k,j);}
      const N=B*B*(BigInt(r+1)*norm(P)+norm(Q)+BigInt(r)*C);
      const J=1+ceilLog(N,beta);
      if(terms.reduce((z,t)=>z+abs(t.c),0n)>N)throw Error("norm");
      terms.sort((a,b)=>a.e-b.e);
      let edges=[],clusters=[],cluster=[];
      for(const t of terms){if(cluster.length&&t.e-cluster.at(-1).e>=J){clusters.push(cluster);cluster=[];}cluster.push(t);}
      if(cluster.length)clusters.push(cluster);
      for(const c of clusters){let lo=c[0].e;
        if(c.reduce((z,t)=>z+t.c*beta**BigInt(t.e-lo),0n)!==0n)throw Error("cluster sum");
        counts.zero_clusters++;
        for(let i=1;i<c.length;i++){let a=c[i-1],b=c[i];edges.push([a.j,b.j,b.k-a.k,b.e-a.e]);}
      }
      counts.adjacent_edges+=edges.length;
      let adj=Array.from({length:r},()=>[]);for(const [i,j,k,d] of edges){adj[i].push([j,k,d]);adj[j].push([i,-k,-d]);}
      let a=Array(r).fill(null),z=Array(r).fill(0),parent=Array(r).fill(-1),depth=Array(r).fill(0);
      let witness=false;
      for(let root=0;root<r;root++)if(a[root]===null){a[root]=0;let qu=[root];
        for(let v=0;v<qu.length;v++){const i=qu[v];for(const [j,k,d] of adj[i]){
          if(a[j]===null){a[j]=a[i]-k;z[j]=z[i]+d;parent[j]=i;depth[j]=depth[i]+1;qu.push(j);}
          else if(k+a[j]-a[i]!==0){
            let ii=i,jj=j,L=1;while(depth[ii]>depth[jj]){ii=parent[ii];L++;}while(depth[jj]>depth[ii]){jj=parent[jj];L++;}while(ii!==jj){ii=parent[ii];jj=parent[jj];L+=2;}
            const c=k+a[j]-a[i],rhs=d-z[j]+z[i];
            if(c*g!==rhs||Math.abs(rhs)>L*(J-1)||L>r)throw Error("cycle");
            witness=true;
          }
        }}
      }
      if(!witness||g>r*(J-1))throw Error("no cycle bound");
      counts.stars++;counts.nonzero_cycle_witnesses++;
    }
  }
  function artificial(beta,g,h,b,C,real=false){
    const x=beta**BigInt(g),m=h.map((t,i)=>beta**BigInt(t)*b[i]);
    let root=1n;for(let i=m.length-1;i>=0;i--)root=m[i]*root-1n;
    const p=C*prod(m),q=C*root;if(root<=0n||p%x!==0n||q<=0n)return;
    let q0=q%x;if(q0===0n)q0=x;
    let P=[0n,p/x],Q=[q0,(q-q0)/x];
    check(beta,g,h,b,C,P,Q);
    counts[real?"genuine_paths":"synthetic_paths"]++;
  }
  for(let j=0;j<320;j++){
    let beta=j%2===0?2n:5n,r=1+rand(24),g=1+rand(28),h=Array.from({length:r},()=>rand(5)),b=Array.from({length:r},()=>BigInt(1+rand(15)));
    h[r-1]+=g+1;for(let i=0;i<r;i++)if(h[i]===0&&b[i]===1n)b[i]=2n;
    artificial(beta,g,h,b,BigInt(1+rand(7)));
  }
  // Actual complete E examples. Enumerate genuine singleton-root high paths by selecting one root-to-vertex chain in a source tree; all off-path descendants are low.
  const inputs=[[2,1,[3]],[6,1,[3,7,13]],[18,4,[3,7,11,13,19,37,79,109,157,313]]];
  for(const [a,e,ps] of inputs){
    const P=ps.map(BigInt),N2=2n**BigInt(a)+1n,N5=5n**BigInt(e)+1n;
    if(N2*N5*prod(P.map(p=>p+1n))!==2n**BigInt(a+1)*5n**BigInt(e)*prod(P))throw Error("E");
    for(const [beta,source] of [[2n,N2],[5n,N5]]){
      const roots=P.filter(p=>source%p===0n);
      function walk(chain){
        const v=chain.at(-1),children=P.filter(p=>(v+1n)%p===0n);
        let h=[],b=[];
        for(let i=0;i<chain.length;i++){
          let m=(chain[i]+1n)/(i+1<chain.length?chain[i+1]:1n),k=0;
          while(m%beta===0n){m/=beta;k++;}h.push(k);b.push(m);
        }
        const C=source/chain[0];
        if(h.reduce((s,v)=>s+v,0)>0)artificial(beta,1,h,b,C,true);
        for(const child of children)walk([...chain,child]);
      }
      for(const root of roots)walk([root]);
    }
  }
  return counts;
}
const a=audit(), b=audit(); if(JSON.stringify(a)!==JSON.stringify(b)) throw Error("nondeterminism"); console.log(JSON.stringify(a,null,2));
