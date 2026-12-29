
const p=1009,mod=x=>(x%p+p)%p,iv=[0];for(let i=1;i<p;i++)iv[i]=mod(i===1?1:-Math.floor(p/i)*iv[p%i]);const dot=(x,y)=>mod(x.reduce((s,a,i)=>s+a*y[i],0)),tr=M=>M[0].map((_,i)=>M.map(x=>x[i]));
function rr(M,n=M[0].length){M=M.map(x=>x.map(mod));let piv=[];for(let j=0,h=0;j<n&&h<M.length;j++){let k=M.findIndex((x,i)=>i>=h&&x[j]);if(k<0)continue;[M[k],M[h]]=[M[h],M[k]];let d=iv[M[h][j]];for(let q=j;q<M[h].length;q++)M[h][q]=mod(M[h][q]*d);for(k=0;k<M.length;k++)if(k!==h&&M[k][j]){d=M[k][j];for(let q=j;q<M[k].length;q++)M[k][q]=mod(M[k][q]-d*M[h][q])}piv.push(j);h++}return [M,piv]}
function ns(M,n=M[0].length){let [R,P]=rr(M,n),S=[];for(let j=0;j<n;j++)if(!P.includes(j)){let v=Array(n).fill(0);v[j]=1;for(let i=0;i<P.length;i++)v[P[i]]=mod(-R[i][j]);S.push(v)}return S}
function sol(M,b){let n=M[0].length,[R,P]=rr(M.map((x,i)=>[...x,b[i]]),n);if(P.length!==n||R.slice(n).some(v=>v[n]))return null;return R.slice(0,n).map(v=>v[n])}
function inverse(M){let n=M.length,[R,P]=rr(M.map((x,i)=>[...x,...Array.from({length:n},(_,j)=>+(i===j))]),n);return P.length===n?R.map(x=>x.slice(n)):null}
function rng(seed){return ()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p}}
const X=[[1,0,1],[0,1,0],[1,1,4]],x0=[1,2,5],W0=[[-2,1,0],[-5,0,1]];
function n0(x){let [a,b]=W0.map(v=>dot(v,x));return [b,mod(-a)]}
function motif(m,seed,raw=null){
 let R=rng(seed),t=raw?raw.t:(()=>{let z=[];for(let i=0;i<3*m;i++){let q=R();while(z.includes(q))q=R();z.push(q)}return z})(),v=raw?raw.v:Array.from({length:m},()=>Array.from({length:4},R)),y=raw?raw.y:Array.from({length:m},()=>Array.from({length:3},()=>Array.from({length:2},R)));
 let edges=[];for(let j=0;j<m;j++)for(let k=j+1;k<m;k++)if(m<=6||[1,3].includes(Math.min(k-j,m-k+j)))edges.push([j,k]);
 const ids=(j,k)=>[3*j,3*j+1,3*j+2,3*k,3*k+1,3*k+2];
 function compat(j,k){let I=ids(j,k),row=Array(3*m).fill(0);for(let i of I){let a=1;for(let h of I)if(h!==i)a=mod(a*(t[i]-t[h]));row[i]=iv[a]}return row}
 let M=edges.map(([j,k])=>compat(j,k)),K=ns(M),er=3*m-K.length;
 let f=[];
 if(m>6){
  if(er!==2*m)return {fail:"edge rank",er};
  f=raw?raw.f:Array(3*m).fill(0);
  if(!raw)for(let u of K){let a=R();f=f.map((x,i)=>mod(x+a*u[i]))}
  if(M.some(x=>dot(x,f)!==0))return {fail:"edge kernel"};
  for(let j=0;j<m;j++)for(let k=j+1;k<m;k++)if(!edges.some(e=>e[0]===j&&e[1]===k)&&dot(compat(j,k),f)===0)return {fail:"nonedge",j,k};
 } else {if(M.some(row=>row.every(x=>!x)))return {fail:"individual edge derivative"}}
 let q0=Array.from({length:m},(_,j)=>{let [a,b,c]=t.slice(3*j,3*j+3);return [mod((b-c)**2),mod(-((a-c)**2)),mod((a-b)**2)]});
 let P=Array.from({length:m},(_,j)=>tr(t.slice(3*j,3*j+3).map(x=>[1,x,mod(x*x)]))),I=P.map(inverse);
 function normal(j,x){let u=I[j].map(r=>dot(r,x));if(u.some(x=>!x))return null;return [iv[u[0]],mod(-iv[u[1]]),iv[u[2]]]}
 let n=P.map((_,j)=>[...X,x0].map(x=>normal(j,x)));if(n.flat().some(x=>!x))return {fail:"new normal"};
 function ell(j,l,x){let u=I[j].map(r=>dot(r,x)),a=y[j][l],bet=[a[1],a[0],mod(a[0]-a[1])];return u.map((x,i)=>mod(x*bet[i]))}
 let L=P.map((_,j)=>X.map((x,l)=>ell(j,l,x)));
 // global theta and shared u0 constraints
 let N0x=X.map(n0),L0=X.map(x=>W0.map(w=>dot(w,x)));
 if(rr(L0)[1].length!==2)return {fail:"u0"};
 for(let l=0;l<3;l++)for(let h=0;h<3;h++)if(h!==l&&!dot(L0[l],N0x[h]))return {fail:"theta",l,h};
 let output=[],source=[];
 for(let k=0;k<m;k++){
  let Nbs=edges.filter(e=>e.includes(k)).map(e=>e[0]===k?e[1]:e[0]),columns=[];
  for(let j of Nbs){
   let N=tr(tr(P[k]).map(x=>normal(j,x))),nulls=ns(N);
   if(nulls.length!==1||nulls[0].some(x=>!x))return {fail:"pole rank",j,k};
   let a=nulls[0],col=[];
   for(let l=0;l<3;l++)for(let h=0;h<2;h++)col.push(mod(a[h]*dot(L[j][l],N.map(r=>r[h]))));
   columns.push(col);
  }
  let Q=tr(P[k]).map(n0),U=tr(Q.slice(0,2)),xi=sol(U,Q[2]);if(!xi||xi.some(x=>!x))return {fail:"B0 pair",k};
  let w=[];
  for(let l=0;l<3;l++)for(let h=0;h<2;h++)w.push(mod(xi[h]*dot(L0[l],Q[h])));
  let cp=rr(tr([...columns,w]))[1];
  if(cp.length!==Nbs.length+1)return {fail:"target combined",k,rank:cp.length};
  output.push({columns,w,cp});
  let a=n[k].map(z=>dot(q0[k],z));if(a.some(x=>!x))return {fail:"source conic",k};
  let Ms=Nbs.map(j=>v[j].map((x,i)=>mod((x-v[k][i])*a[i])));
  if(rr(Ms)[1].length!==4)return {fail:"source input",k};
  source.push(Ms);
 }
 return {m,seed,t,v,y,f,edges,er,edgePivots:rr(M)[1],q0,output,source,L0,N0x};
}

const D=require("./AOP-2-A3-Gap4-Odd-Ceil-Motif-Exact-Raw.json");if(D.prime!==p)throw Error("prime");
for(let R of D.cases){let Q=motif(R.m,R.seed,R);if(Q.fail||JSON.stringify(Q)!==JSON.stringify(R))throw Error("replay mismatch "+R.m);console.log(R.m,R.er,R.output[0].cp.length);}
