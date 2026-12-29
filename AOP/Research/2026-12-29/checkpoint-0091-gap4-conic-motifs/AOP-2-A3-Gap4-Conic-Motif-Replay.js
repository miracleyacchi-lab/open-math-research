
const p=1009,mod=x=>(x%p+p)%p,iv=[0];for(let i=1;i<p;i++)iv[i]=mod(i===1?1:-Math.floor(p/i)*iv[p%i]);const dot=(x,y)=>mod(x.reduce((s,a,i)=>s+a*y[i],0)),tr=M=>M[0].map((_,i)=>M.map(x=>x[i]));
function rr(M,n=M[0].length){M=M.map(x=>x.map(mod));let piv=[];for(let j=0,h=0;j<n&&h<M.length;j++){let k=M.findIndex((x,i)=>i>=h&&x[j]);if(k<0)continue;[M[k],M[h]]=[M[h],M[k]];let d=iv[M[h][j]];for(let q=j;q<M[h].length;q++)M[h][q]=mod(M[h][q]*d);for(k=0;k<M.length;k++)if(k!==h&&M[k][j]){d=M[k][j];for(let q=j;q<M[k].length;q++)M[k][q]=mod(M[k][q]-d*M[h][q])}piv.push(j);h++}return [M,piv]}
function ns(M,n=M[0].length){let [R,P]=rr(M,n),S=[];for(let j=0;j<n;j++)if(!P.includes(j)){let v=Array(n).fill(0);v[j]=1;for(let i=0;i<P.length;i++)v[P[i]]=mod(-R[i][j]);S.push(v)}return S}
function sol(M,b){let n=M[0].length,[R,P]=rr(M.map((x,i)=>[...x,b[i]]),n);if(P.length!==n||R.slice(n).some(v=>v[n]))return null;return R.slice(0,n).map(v=>v[n])}
function inverse(M){let n=M.length,[R,P]=rr(M.map((x,i)=>[...x,...Array.from({length:n},(_,j)=>+(i===j))]),n);return P.length===n?R.map(x=>x.slice(n)):null}
function rng(seed){return ()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p}}
function motif(m,seed,raw=null){
 let R=rng(seed),t=raw?raw.t:(()=>{let z=[];for(let i=0;i<3*m;i++){let q=R();while(z.includes(q))q=R();z.push(q)}return z})(),v=raw?raw.v:Array.from({length:m},()=>Array.from({length:3},R)),y=raw?raw.y:Array.from({length:m},()=>Array.from({length:2},()=>Array.from({length:2},R))),X=[[1,0,1],[0,1,0]],Xtest=[[[1,0,0],[0,1,0]],[[1,0,0],[0,0,1]]];
 let edges=[];for(let j=0;j<m;j++)for(let k=j+1;k<m;k++)if(Math.min(k-j,m-k+j)===1||Math.min(k-j,m-k+j)===3)edges.push([j,k]);
 const ids=(j,k)=>[3*j,3*j+1,3*j+2,3*k,3*k+1,3*k+2];
 function compat(j,k){let I=ids(j,k),row=Array(3*m).fill(0);for(let i of I){let a=1;for(let h of I)if(h!==i)a=mod(a*(t[i]-t[h]));row[i]=iv[a]}return row}
 let M=edges.map(([j,k])=>compat(j,k)),K=ns(M),er=3*m-K.length;if(er!==2*m)return {fail:"edge rank",er};
 let f=raw?raw.f:Array(3*m).fill(0);if(!raw)for(let u of K){let a=R();f=f.map((x,i)=>mod(x+a*u[i]))}if(M.some(x=>dot(x,f)!==0))return {fail:'edge kernel'};
 for(let j=0;j<m;j++)for(let k=j+1;k<m;k++)if(!edges.some(e=>e[0]===j&&e[1]===k)&&dot(compat(j,k),f)===0)return {fail:"nonedge",j,k};
 let edgeR={};for(let [j,k] of edges){let I=ids(j,k),U=I.map(i=>[1,t[i],mod(t[i]**2),mod(t[i]**3),mod(t[i]**4)]),q=sol(U,I.map(i=>mod(-f[i])));if(!q)return {fail:"quartic",j,k};edgeR[j+","+k]=q;edgeR[k+","+j]=q;}
 function cross(q,s,t){return mod(2*q[0]+q[1]*(s+t)+2*q[2]*s*t+q[3]*(s*t*t+t*s*s)+2*q[4]*s*s*t*t)}
 function qcross(q,j){let [a,b,c]=t.slice(3*j,3*j+3);return [cross(q,b,c),mod(-cross(q,a,c)),cross(q,a,b)]}
 let q0=t.filter((_,i)=>i%3===0).map((_,j)=>{let [a,b,c]=t.slice(3*j,3*j+3);return [mod((b-c)**2),mod(-((a-c)**2)),mod((a-b)**2)]});
 let P=Array.from({length:m},(_,j)=>tr(t.slice(3*j,3*j+3).map(x=>[1,x,mod(x*x)]))),I=P.map(inverse);
 function normal(j,x){let u=I[j].map(r=>dot(r,x));if(u.some(x=>!x))return null;return [iv[u[0]],mod(-iv[u[1]]),iv[u[2]]]}
 let n=P.map((_,j)=>X.map(x=>normal(j,x)));if(n.flat().some(x=>!x))return {fail:"new normal"};
 function ell(j,l,x){let u=I[j].map(r=>dot(r,x)),a=y[j][l],bet=[a[1],a[0],mod(a[0]-a[1])];return u.map((x,i)=>mod(x*bet[i]))}
 let L=P.map((_,j)=>X.map((x,l)=>ell(j,l,x)));
 // output residues
 let output=[];
 for(let k=0;k<m;k++){
  let Nbs=edges.filter(e=>e.includes(k)).map(e=>e[0]===k?e[1]:e[0]),columns=[];
  for(let j of Nbs){
   let N=tr(tr(P[k]).map(x=>normal(j,x))),nulls=ns(N);
   if(nulls.length!==1||nulls[0].some(x=>!x))return {fail:"pole rank",j,k};
   let a=nulls[0],col=[];
   for(let l=0;l<2;l++)for(let h=0;h<2;h++)col.push(mod(a[h]*dot(L[j][l],N.map(r=>r[h]))));
   columns.push(col);
  }
  if(rr(tr(columns))[1].length!==4)return {fail:"target output",k};
  output.push(columns);
 }
 let res=[],global=Array.from({length:10},()=>[]);
 for(let j=0;j<m;j++){
  let Nbs=edges.filter(e=>e.includes(j)).map(e=>e[0]===j?e[1]:e[0]),a=dot(q0[j],n[j][0]),b=dot(q0[j],n[j][1]);
  if(!a||!b)return {fail:"off conic",j}
  let MD=Nbs.map(k=>[mod((v[k][0]-v[j][0])*a),mod((v[k][1]-v[j][1])*b),mod(v[k][2]-v[j][2])]);
  let ND=Nbs.map(k=>qcross(edgeR[j+","+k],j).map(x=>mod((v[k][2]-v[j][2])*x)));
  let w=ns(tr(MD));if(w.length!==1)return {fail:"source order 0",j};
  let uNull=ns([q0[j],tr(ND).map(x=>dot(w[0],x))]);if(uNull.length!==1)return {fail:"source order 1",j};
  let u=uNull[0],soln=sol(MD,ND.map(x=>mod(-dot(x,u))));if(!soln)return {fail:"source solve",j};
  res.push({u,soln,MD,ND});
  let [a1,a2]=soln;
  for(let l=0;l<2;l++){
   let vother=l===0?a2:a1,vl=l===0?a1:a2;
   global[5*l].push(mod(vother*dot(L[j][l],n[j][1-l])));
   global[5*l+1].push(mod(-v[j][2]*dot(L[j][l],u)));
   global[5*l+2].push(dot(L[j][l],u));
   for(let h=0;h<2;h++)global[5*l+3+h].push(mod(vl*dot(ell(j,l,Xtest[l][h]),n[j][l])));
  }
 }
 let gr=rr(global)[1];
 if(gr.length!==10)return {fail:"global residual",rank:gr.length};
 return {m,seed,t,v,y,f,edges,er,edgePivots:rr(M)[1],edgeR,q0,res,output,global,gr};
}

for(let part of [1,2]){
 const D=require("./AOP-2-A3-Gap4-Conic-Motif-Exact-Raw"+part+".json");
 if(D.prime!==p)throw Error("wrong prime");
 for(const R of D.cases){const Q=motif(R.m,R.seed,R);if(Q.fail||JSON.stringify(Q)!==JSON.stringify(R))throw Error("literal replay mismatch "+R.m);console.log(R.m,R.er,R.gr.length);}
}
