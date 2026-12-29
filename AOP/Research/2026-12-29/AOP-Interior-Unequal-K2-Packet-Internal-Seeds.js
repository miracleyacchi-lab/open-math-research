const P=1009,mod=x=>((x%P)+P)%P;let inv=Array(P).fill(0);inv[1]=1;for(let i=2;i<P;i++)inv[i]=mod(-Math.floor(P/i)*inv[P%i]);
function rng(seed){let x=seed>>>0;return()=>{x^=x<<13;x^=x>>>17;x^=x<<5;return 1+(x>>>0)%(P-1)}}
function rr(rows,n){const a=rows.map(r=>r.map(mod)),piv=[],ids=a.map((_,i)=>i);let det=1,r=0;for(let c=0;c<n&&r<a.length;c++){let i=r;while(i<a.length&&!a[i][c])i++;if(i===a.length)continue;if(i!==r){[a[i],a[r]]=[a[r],a[i]];[ids[i],ids[r]]=[ids[r],ids[i]];det=mod(-det)}let v=a[r][c];det=mod(det*v);for(let j=c;j<n;j++)a[r][j]=mod(a[r][j]*inv[v]);for(let i=0;i<a.length;i++)if(i!==r&&a[i][c]){let u=a[i][c];for(let j=c;j<n;j++)a[i][j]=mod(a[i][j]-u*a[r][j])}piv.push(c);r++;}return {a,piv,r,det,ids:ids.slice(0,r)}}
function nul(rows,n){let R=rr(rows,n),set=new Set(R.piv),free=Array.from({length:n},(_,i)=>i).filter(i=>!set.has(i));let basis=free.map(c=>{let v=Array(n).fill(0);v[c]=1;for(let i=0;i<R.r;i++)v[R.piv[i]]=mod(-R.a[i][c]);return v});return {basis,free,R:{piv:R.piv,r:R.r,det:R.det,ids:R.ids}}}
const dot=(a,b)=>mod(a.reduce((z,x,i)=>mod(z+x*b[i]),0));
function test(k,H,L,seed){let M=k*(H+L)+H,ds=[M,M,M],S=3*(M-1),a=S*L/(H+L),b=S*H/(H+L);if(!Number.isInteger(a)||!Number.isInteger(b))throw Error('ratio');
 let q=k*S+b,cols=M*S,nExtra=cols-q,R=rng(seed),coord=[];for(let i=0;i<M;i++)for(let ax=0;ax<3;ax++)for(let j=0;j<M;j++)if(j!==i){let v=[i,i,i];v[ax]=j;coord.push(v)}
 let points=Array.from({length:nExtra},()=>Array.from({length:3},()=>Array.from({length:M},R)));
 let proj=points.map(v=>coord.map(c=>mod(mod(v[0][c[0]]*v[1][c[1]])*v[2][c[2]])));
 let Q=nul(proj,cols);if(Q.R.r!==nExtra)return {ok:false,why:'pure rank',k,H,L,seed};
 let groups=[],ctr=0;for(let j=0;j<H+L;j++){let hi=j<H,m=hi?k+1:k,inds=Array.from({length:m},()=>ctr++);let ci=inds.flatMap(i=>Array.from({length:S},(_,s)=>i*S+s));let V=Q.basis.map(r=>ci.map(c=>r[c]));let K=hi?nul(V,ci.length):nul(ci.map(c=>Q.basis.map(r=>r[c])),q);if(K.basis.length!==(hi?a:b))return {ok:false,why:'group rank',k,H,L,seed};groups.push({hi,inds,ci,K});}
 let lambda=Array.from({length:L},()=>Array.from({length:H},()=>Array.from({length:k+1},R)));
 let transfer=[];for(let l=0;l<L;l++)for(let f of groups[H+l].K.basis){let row=[];for(let h=0;h<H;h++)for(let z of groups[h].K.basis){let o=0;for(let i=0;i<k+1;i++){let v=Array(S).fill(0).map((_,s)=>z[i*S+s]);let u=Q.basis.map(r=>dot(r.slice(groups[h].inds[i]*S,(groups[h].inds[i]+1)*S),v));o=mod(o+lambda[l][h][i]*dot(f,u));}row.push(o);}transfer.push(row);}
 let T=rr(transfer,H*a),ok=T.r===H*a;
 return {ok,k,H,L,M,S,a,b,q,nExtra,seed,points,lambda,Q:{free:Q.free,R:Q.R},groups:groups.map(g=>({hi:g.hi,inds:g.inds,K:g.K})),transfer,T:{r:T.r,piv:T.piv,ids:T.ids,det:T.det}};
}
const out=[test(2,1,2,0x61201),test(2,2,1,0x61202)];if(out.some(z=>!z.ok)||out[0].T.det!==794||out[1].T.det!==247)throw Error('packet rank mismatch');console.log(JSON.stringify(out));