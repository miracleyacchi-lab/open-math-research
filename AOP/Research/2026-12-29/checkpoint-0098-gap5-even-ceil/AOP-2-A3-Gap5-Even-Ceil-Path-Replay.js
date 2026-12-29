
const p=1009,mod=x=>(x%p+p)%p,iv=[0];for(let i=1;i<p;i++)iv[i]=mod(i===1?1:-Math.floor(p/i)*iv[p%i]);const dot=(x,y)=>mod(x.reduce((s,a,i)=>s+a*y[i],0)),tr=M=>M[0].map((_,i)=>M.map(x=>x[i]));
function rr(M,n=M[0].length){M=M.map(x=>x.map(mod));let piv=[];for(let j=0,h=0;j<n&&h<M.length;j++){let k=M.findIndex((x,i)=>i>=h&&x[j]);if(k<0)continue;[M[k],M[h]]=[M[h],M[k]];let d=iv[M[h][j]];for(let q=j;q<M[h].length;q++)M[h][q]=mod(M[h][q]*d);for(k=0;k<M.length;k++)if(k!==h&&M[k][j]){d=M[k][j];for(let q=j;q<M[k].length;q++)M[k][q]=mod(M[k][q]-d*M[h][q])}piv.push(j);h++}return [M,piv]}
function ns(M,n=M[0].length){let [R,P]=rr(M,n),S=[];for(let j=0;j<n;j++)if(!P.includes(j)){let v=Array(n).fill(0);v[j]=1;for(let i=0;i<P.length;i++)v[P[i]]=mod(-R[i][j]);S.push(v)}return S}
function sol(M,b){let n=M[0].length,[R,P]=rr(M.map((x,i)=>[...x,b[i]]),n);if(P.length!==n||R.slice(n).some(v=>v[n]))return null;return R.slice(0,n).map(v=>v[n])}
function inverse(M){let n=M.length,[R,P]=rr(M.map((x,i)=>[...x,...Array.from({length:n},(_,j)=>+(i===j))]),n);return P.length===n?R.map(x=>x.slice(n)):null}
function rng(seed){return ()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p}}

const X=[[1,0,1],[0,1,0],[1,1,4]],Xtest=[[[1,0,0],[0,1,0]],[[1,0,0],[0,0,1]],[[1,0,0],[0,1,0]]];
function pathceil(m,seed,raw=null){
 let R=rng(seed),t=raw?raw.t:(()=>{let z=[];for(let i=0;i<3*m;i++){let q=R();while(z.includes(q))q=R();z.push(q)}return z})(),v=raw?raw.v:Array.from({length:m},()=>Array.from({length:4},R)),y=raw?raw.y:Array.from({length:m},()=>Array.from({length:3},()=>Array.from({length:2},R)));
 let edges=[];for(let j=0;j<m;j++)for(let k=j+1;k<m;k++)if(k-j<=3)edges.push([j,k]);const ids=(j,k)=>[3*j,3*j+1,3*j+2,3*k,3*k+1,3*k+2];
 function compat(j,k){let I=ids(j,k),row=Array(3*m).fill(0);for(let i of I){let a=1;for(let h of I)if(h!==i)a=mod(a*(t[i]-t[h]));row[i]=iv[a]}return row}
 let C=edges.map(([j,k])=>compat(j,k)),K=ns(C),er=3*m-K.length;if(er!==3*m-6)return {fail:"edge rank",er};
 let f=raw?raw.f:Array(3*m).fill(0);if(!raw)for(let u of K){let a=R();f=f.map((x,i)=>mod(x+a*u[i]))}if(C.some(x=>dot(x,f)!==0))return {fail:"edge kernel"};
 for(let j=0;j<m;j++)for(let k=j+4;k<m;k++)if(!dot(compat(j,k),f))return {fail:"nonedge"};
 let edgeR={};for(let [j,k] of edges){let I=ids(j,k),U=I.map(i=>[1,t[i],mod(t[i]**2),mod(t[i]**3),mod(t[i]**4)]),q=sol(U,I.map(i=>mod(-f[i])));if(!q)return {fail:"quartic"};edgeR[j+","+k]=q;edgeR[k+","+j]=q;}
 function cross(q,s,t){return mod(2*q[0]+q[1]*(s+t)+2*q[2]*s*t+q[3]*(s*t*t+t*s*s)+2*q[4]*s*s*t*t)}
 function qcross(q,j){let [a,b,c]=t.slice(3*j,3*j+3);return [cross(q,b,c),mod(-cross(q,a,c)),cross(q,a,b)]}
 let q0=Array.from({length:m},(_,j)=>{let [a,b,c]=t.slice(3*j,3*j+3);return [mod((b-c)**2),mod(-((a-c)**2)),mod((a-b)**2)]});
 let P=Array.from({length:m},(_,j)=>tr(t.slice(3*j,3*j+3).map(x=>[1,x,mod(x*x)]))),I=P.map(inverse);
 function normal(j,x){let u=I[j].map(r=>dot(r,x));if(u.some(x=>!x))return null;return [iv[u[0]],mod(-iv[u[1]]),iv[u[2]]]}
 let n=P.map((_,j)=>X.map(x=>normal(j,x)));if(n.flat().some(x=>!x))return {fail:"new normal"};
 function ell(j,l,x){let u=I[j].map(r=>dot(r,x)),a=y[j][l],bet=[a[1],a[0],mod(a[0]-a[1])];return u.map((x,i)=>mod(x*bet[i]))}
 let L=P.map((_,j)=>X.map((x,l)=>ell(j,l,x)));
 let out=[];
 for(let k=0;k<m;k++){
  let Nbs=edges.filter(e=>e.includes(k)).map(e=>e[0]===k?e[1]:e[0]),columns=[];
  for(let j of Nbs){let N=tr(tr(P[k]).map(x=>normal(j,x))),Z=ns(N);if(Z.length!==1||Z[0].some(x=>!x))return {fail:"pole rank"};
    let a=Z[0],col=[];for(let l=0;l<3;l++)for(let h=0;h<2;h++)col.push(mod(a[h]*dot(L[j][l],N.map(r=>r[h]))));columns.push(col);}
  if(rr(tr(columns))[1].length!==Nbs.length)return {fail:"output",k};out.push(columns);
 }
 let result=[],global=Array.from({length:18},()=>[]);
 for(let j=0;j<m;j++){
  let Nbs=edges.filter(e=>e.includes(j)).map(e=>e[0]===j?e[1]:e[0]),a=n[j].map(x=>dot(q0[j],x));if(a.some(x=>!x))return {fail:"off conic"};
  let M=Nbs.map(k=>[...a.map((x,i)=>mod((v[k][i]-v[j][i])*x)),mod(v[k][3]-v[j][3])]),N=Nbs.map(k=>qcross(edgeR[j+","+k],j).map(x=>mod((v[k][3]-v[j][3])*x))),mp=rr(M)[1];
  if(mp.length!==Math.min(4,Nbs.length))return {fail:"source M",j};
  let W=Nbs.length>4?ns(tr(M)):[],U=ns([q0[j],...W.map(w=>tr(N).map(x=>dot(w,x)))]);
  if(U.length!==6-Math.max(4,Nbs.length))return {fail:"source N",j};
  let res=[];
  for(let u of U){
   let z;
   if(Nbs.length===3){let q=[0,1,2,3].find(i=>!mp.includes(i)),E=Array(4).fill(0);E[q]=1;z=sol([...M,E],[...N.map(x=>mod(-dot(x,u))),0]);}
   else z=sol(M,N.map(x=>mod(-dot(x,u))));
   if(!z)return {fail:"source solve",j};
   res.push({u,z,type:"ordinary"});
  }
  if(Nbs.length===3){let Z=ns(M);if(Z.length!==1||Z[0].slice(0,3).every(x=>!x))return {fail:"endpoint"};res.push({u:[0,0,0],z:Z[0],type:"endpoint-scaled"});}
  if(res.length!==6-Nbs.length)return {fail:"res dimension"};
  for(let {u,z} of res)for(let l=0;l<3;l++){
   let hlist=[0,1,2].filter(h=>h!==l);
   for(let k=0;k<2;k++)global[6*l+k].push(mod(z[hlist[k]]*dot(L[j][l],n[j][hlist[k]])));
   global[6*l+2].push(dot(L[j][l],u));global[6*l+3].push(mod(-v[j][3]*dot(L[j][l],u)));
   for(let h=0;h<2;h++)global[6*l+4+h].push(mod(z[l]*dot(ell(j,l,Xtest[l][h]),n[j][l])));
  }
  result.push({M,N,res});
 }
 let gp=rr(global)[1];if(gp.length!==12)return {fail:"global rank",rank:gp.length};
 return {m,seed,t,v,y,f,edges,er,edgePivots:rr(C)[1],out,result,global,gp};
}
function transcheck(R){
 const {m,t}=R, checks=[];
 for(let a=0;a+3<m;a++)for(let k=a;k<=a+3;k++){
  const U=[3*k,3*k+1,3*k+2],rows=[];
  for(let j=a;j<=a+3;j++)if(j!==k){
   let V=[3*j,3*j+1,3*j+2],I=[...U,...V];
   rows.push(U.map(i=>{let z=1;for(let h of I)if(h!==i)z=mod(z*(t[i]-t[h]));return iv[z]}))
  }
  let p=rr(rows)[1];if(p.length!==3)throw Error("transfer "+m+" "+a+" "+k);checks.push(p)
 }
 return checks;
}

for(let i of [1,2]){let D=require("./AOP-2-A3-Gap5-Even-Ceil-Path-Exact-Raw"+i+".json");if(D.prime!==p)throw Error("prime");for(let R of D.cases){let Q=pathceil(R.m,R.seed,R);Q.transfers=transcheck(Q);if(Q.fail||JSON.stringify(Q)!==JSON.stringify(R))throw Error("replay mismatch "+R.m);console.log(R.m,R.er,R.gp.length,Q.transfers.length);}}
