
const p=1009,mod=x=>(x%p+p)%p,iv=[0];for(let i=1;i<p;i++)iv[i]=mod(i===1?1:-Math.floor(p/i)*iv[p%i]);const dot=(x,y)=>mod(x.reduce((s,a,i)=>s+a*y[i],0)),tr=M=>M[0].map((_,i)=>M.map(x=>x[i]));
function rr(M,n=M[0].length){M=M.map(x=>x.map(mod));let piv=[];for(let j=0,h=0;j<n&&h<M.length;j++){let k=M.findIndex((x,i)=>i>=h&&x[j]);if(k<0)continue;[M[k],M[h]]=[M[h],M[k]];let d=iv[M[h][j]];for(let q=j;q<M[h].length;q++)M[h][q]=mod(M[h][q]*d);for(k=0;k<M.length;k++)if(k!==h&&M[k][j]){d=M[k][j];for(let q=j;q<M[k].length;q++)M[k][q]=mod(M[k][q]-d*M[h][q])}piv.push(j);h++}return [M,piv]}
function ns(M,n=M[0].length){let [R,P]=rr(M,n),S=[];for(let j=0;j<n;j++)if(!P.includes(j)){let v=Array(n).fill(0);v[j]=1;for(let i=0;i<P.length;i++)v[P[i]]=mod(-R[i][j]);S.push(v)}return S}
function sol(M,b){let n=M[0].length,[R,P]=rr(M.map((x,i)=>[...x,b[i]]),n);if(P.length!==n||R.slice(n).some(v=>v[n]))return null;return R.slice(0,n).map(v=>v[n])}
function inverse(M){let n=M.length,[R,P]=rr(M.map((x,i)=>[...x,...Array.from({length:n},(_,j)=>+(i===j))]),n);return P.length===n?R.map(x=>x.slice(n)):null}
function rng(seed){return ()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p}}


function seedFloor(m,seed,raw=null){let a=3,b=2*m+1,c=2*m+6,r=3*m+4,k=r-c,R=rng(seed),marks=raw?raw.marks:Array.from({length:r},()=>[Array.from({length:a},R),Array.from({length:b},R),Array.from({length:k},R)]);
 const tensor=(x,y)=>x.flatMap(u=>y.map(v=>mod(u*v))),std=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
 let W=ns(marks.map(([x,y])=>tensor(x,y)),a*b);if(W.length!==a*b-r)return {fail:"radial"};
 let G=marks.map(mark=>mark[2]);if(rr(G)[1].length!==k||G.some((_,i)=>rr(G.filter((x,j)=>i!==j))[1].length!==k))return {fail:"G"};
 let rows=[],dims=[];
 for(let [x,y,g] of marks){let V=[...std(a).map(u=>tensor(u,y)),...std(b).map(v=>tensor(x,v))],N=ns(V.map(v=>W.map(w=>dot(v,w))),W.length);dims.push(N.length);rows.push(...N.map(u=>tensor(u,g)))}
 let piv=rr(rows,k*W.length)[1];if(piv.length!==k*W.length)return {fail:"Gale",rank:piv.length};
 return {m,a,b,c,r,seed,marks,dims,domain:rows.length,codomain:k*W.length,piv};
}

for(let R of require("./AOP-2-A3-Gap5-Odd-Floor-Small-Exact-Raw.json").cases){let Q=seedFloor(R.m,R.seed,R);if(Q.fail||JSON.stringify(Q)!==JSON.stringify(R))throw Error("replay");console.log(R.m,R.domain,R.codomain,R.piv.length);}
