
const p=1009,mod=x=>(x%p+p)%p,iv=[0];for(let i=1;i<p;i++)iv[i]=mod(i===1?1:-Math.floor(p/i)*iv[p%i]);const dot=(x,y)=>mod(x.reduce((s,a,i)=>s+a*y[i],0)),tr=M=>M[0].map((_,i)=>M.map(x=>x[i]));
function rr(M,n=M[0].length){M=M.map(x=>x.map(mod));let piv=[];for(let j=0,h=0;j<n&&h<M.length;j++){let k=M.findIndex((x,i)=>i>=h&&x[j]);if(k<0)continue;[M[k],M[h]]=[M[h],M[k]];let d=iv[M[h][j]];for(let q=j;q<M[h].length;q++)M[h][q]=mod(M[h][q]*d);for(k=0;k<M.length;k++)if(k!==h&&M[k][j]){d=M[k][j];for(let q=j;q<M[k].length;q++)M[k][q]=mod(M[k][q]-d*M[h][q])}piv.push(j);h++}return [M,piv]}
function ns(M,n=M[0].length){let [R,P]=rr(M,n),S=[];for(let j=0;j<n;j++)if(!P.includes(j)){let v=Array(n).fill(0);v[j]=1;for(let i=0;i<P.length;i++)v[P[i]]=mod(-R[i][j]);S.push(v)}return S}
function sol(M,b){let n=M[0].length,[R,P]=rr(M.map((x,i)=>[...x,b[i]]),n);if(P.length!==n||R.slice(n).some(v=>v[n]))return null;return R.slice(0,n).map(v=>v[n])}
function inverse(M){let n=M.length,[R,P]=rr(M.map((x,i)=>[...x,...Array.from({length:n},(_,j)=>+(i===j))]),n);return P.length===n?R.map(x=>x.slice(n)):null}
function rng(seed){return ()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p}}


function matmul(A,B){let T=tr(B);return A.map(x=>T.map(y=>dot(x,y)))}
function gridtest(a,k,l,seed,raw=null){
 let u=k+l,U=l*u,V=k*u,R=a*k/u,C=a*l/u,n=a*k*l,K=Math.ceil(a*(a-2)*k*l/(u*u))-1,capB=C*(R-1),capC=R*(C-1);
 if(!Number.isInteger(R)||!Number.isInteger(C)||R>V||K<capC||K>capB)return {fail:"arithmetic",K,capB,capC};
 let cells=[];for(let p=0;p<U;p++)for(let j=0;j<R;j++)cells.push([p,(p*R+j)%V]);
 let rr0=Array.from({length:U},(_,p)=>cells.map((x,i)=>x[0]===p?i:-1).filter(x=>x>=0)),cc0=Array.from({length:V},(_,q)=>cells.map((x,i)=>x[1]===q?i:-1).filter(x=>x>=0));
 let F=rng(seed),X=raw?raw.X:Array.from({length:n},()=>Array.from({length:a},F)),Y=raw?raw.Y:Array.from({length:n},()=>Array.from({length:a},F)),wb=raw?raw.wb:Array.from({length:n},()=>Array.from({length:U},F)),wc=raw?raw.wc:Array.from({length:n},()=>Array.from({length:V},F)),dy=raw?raw.dy:Array.from({length:n},()=>Array.from({length:U},F));
 let removed=raw?raw.removed:Array.from({length:n},(_,i)=>i);if(!raw){for(let i=removed.length-1;i>0;i--){let j=F()%(i+1);[removed[i],removed[j]]=[removed[j],removed[i]]}removed=removed.slice(0,K).sort((a,b)=>a-b)}
 const zeros=(r,c)=>Array.from({length:r},()=>Array(c).fill(0));
 let lb=[],lc=[],BR=[],CR=[],MB=[],MC=[],BK=[],CK=[];
 // donor C column q, receiver B row pR
 for(let q=0;q<V;q++){
  let duals=[],invs=[];
  for(let p=0;p<U;p++){let I=inverse(tr([...cc0[q].map(i=>X[i]),...rr0[p].map(i=>Y[i])]));if(!I)return {fail:"cross B"};invs.push(I)}
  for(let i of removed){let p=cells[i][0],j=rr0[p].indexOf(i);duals.push(invs[p][C+j]);}
  lb.push(duals);
  let P=[];for(let u of cc0[q])for(let v of rr0[cells[u][0]])if(u!==v)P.push([u,v]);BR.push(P);
  let M=duals.map((f,h)=>P.map(([u,v])=>mod(dot(f,X[v])*(wb[u][cells[removed[h]][0]]-wb[v][cells[removed[h]][0]]))));
  if(rr(M)[1].length!==K)return {fail:"MB",q};MB.push(M);BK.push(ns(M));
 }
 for(let p=0;p<U;p++){
  let duals=[],invs=[];
  for(let q=0;q<V;q++){let I=inverse(tr([...rr0[p].map(i=>X[i]),...cc0[q].map(i=>Y[i])]));if(!I)return {fail:"cross C"};invs.push(I)}
  for(let i of removed){let q=cells[i][1],j=cc0[q].indexOf(i);duals.push(invs[q][R+j]);}
  lc.push(duals);let P=[];for(let u of rr0[p])for(let v of cc0[cells[u][1]])if(u!==v)P.push([u,v]);CR.push(P);
  let M=duals.map((f,h)=>P.map(([u,v])=>mod(dot(f,X[v])*(wc[u][cells[removed[h]][1]]-wc[v][cells[removed[h]][1]]))));
  if(rr(M)[1].length!==capC)return {fail:"MC",p};MC.push(M);CK.push(ns(tr(M)));
 }
 let T=[];
 for(let p=0;p<U;p++){
  let blocks=[];
  for(let q=0;q<V;q++){
   let occ=cells.findIndex(x=>x[0]===p&&x[1]===q),I=null;
   if(occ<0){I=inverse(tr([...rr0[p].map(i=>X[i]),...cc0[q].map(i=>X[i])]));if(!I)return {fail:"diag empty"}}
   let M=zeros(K,BR[q].length);
   for(let h=0;h<K;h++){
    let f=lc[p][h],Z=cells[removed[h]][1];
    for(let j=0;j<BR[q].length;j++){
     let [u,v]=BR[q][j],w=dot(f,X[v])*wc[u][Z],D=mod(dy[u][p]-dy[v][p]);
     if(occ>=0)w-=dot(f,X[v])*wc[occ][Z];
     else {for(let z=0;z<cc0[q].length;z++){let i=cc0[q][z];w-=dot(I[R+z],X[v])*dot(f,X[i])*wc[i][Z]}}
     M[h][j]=mod(D*w);
    }
   }
   blocks.push(matmul(matmul(CK[p],M),tr(BK[q])));
  }
  for(let z=0;z<CK[p].length;z++)T.push(blocks.flatMap(A=>A[z]));
 }
 let rk=rr(T)[1].length,need=U*(K-capC);
 return {a,k,l,U,V,R,C,K,capB,capC,need,rk,seed,cells,removed,X,Y,wb,wc,dy,T};
}

for(let i=1;i<=9;i++){
 let D=require("./AOP-2-General-Grid-Orientation-Transfer-Exact-Raw"+i+".json");if(D.prime!==p)throw Error("prime");
 let R=D.cases[0];if(D.parts)Object.assign(R,require("./AOP-2-General-Grid-Orientation-Transfer-Exact-Raw"+i+"a.json"),require("./AOP-2-General-Grid-Orientation-Transfer-Exact-Raw"+i+"b.json"));
 let Q=gridtest(R.a,R.k,R.l,R.seed,R);if(Q.fail||Q.rk!==R.rk||Q.need!==R.need||Q.rk!==Q.need)throw Error("rank mismatch "+i);
 console.log(R.a,R.k,R.l,R.K,R.capB,R.capC,R.rk,R.need);
}
