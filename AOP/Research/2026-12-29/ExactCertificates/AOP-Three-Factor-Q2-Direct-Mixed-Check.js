// Independent exact mixed two-slot check for the geometry lane's existing 4x4 and 3x6 points.
// Node-compatible, no dependencies. Arithmetic in F_251, no project or H3 changes.
const cores=[{"a":4,"b":4,"base":[[91,24,50,4,109,108],[3,94,56,34,35,117],[102,33,37,108,1,38],[116,105,63,115,32,43],[49,7,46,38,98,105],[30,98,70,110,74,17],[26,54,58,83,90,4],[110,54,113,35,68,56]],"single":[[[117,63,69,69,125,39],[70,7,69,89,51,17],[81,69,16,95,64,71]],[[36,25,37,57,49,21],[95,60,88,49,109,100],[22,73,119,20,21,69]]],"clusters":[{"t":0,"v":[[27,73,51,99,63,125],[66,111,46,99,91,42],[79,93,33,99,97,15],[52,3,92,99,85,73]],"d":209},{"t":1,"v":[[29,30,8,108,22,100],[29,86,118,71,13,43],[29,102,72,24,83,106],[29,19,75,54,38,85]],"d":72}]},{"a":3,"b":6,"base":[[2,57,64,15,16,59,48],[67,42,45,28,21,42,63],[60,63,70,37,30,45,32],[47,66,9,24,59,4,67],[12,55,60,19,28,17,12],[31,50,23,44,43,44,41],[4,63,8,11,20,19,22],[53,2,15,56,23,40,9],[34,39,58,11,32,1,66]],"single":[[],[[65,54,35,44,31,64,43],[6,17,30,45,44,11,48],[39,50,55,30,1,36,57]]],"clusters":[{"t":1,"v":[[54,29,60,25,58,29,10],[54,8,23,10,35,2,7],[54,61,10,3,14,47,68],[54,46,15,18,25,48,61]],"d":94}]}];
const p=251;const mod=x=>((x%p)+p)%p,inv=Array(p).fill(0);for(let i=1;i<p;i++)for(let j=1;j<p;j++)if(i*j%p===1)inv[i]=j;
function rref(M){let a=M.map(x=>x.map(mod)),piv=[],rows=Array.from({length:a.length},(_,i)=>i),r=0,d=1;for(let c=0;c<a[0].length&&r<a.length;c++){let k=r;while(k<a.length&&!a[k][c])k++;if(k===a.length)continue;if(k!==r){[a[k],a[r]]=[a[r],a[k]];[rows[k],rows[r]]=[rows[r],rows[k]];d=mod(-d);}d=mod(d*a[r][c]);const b=inv[a[r][c]];for(let j=c;j<a[0].length;j++)a[r][j]=mod(a[r][j]*b);for(let i=0;i<a.length;i++)if(i!==r){const z=a[i][c];if(z)for(let j=c;j<a[0].length;j++)a[i][j]=mod(a[i][j]-z*a[r][j]);}piv.push(c);r++;}return {a,piv,rows:rows.slice(0,r),r,d};}
function nullspace(M){const n=M[0].length,{a,piv}=rref(M),out=[];for(let j=0;j<n;j++)if(!piv.includes(j)){const v=Array(n).fill(0);v[j]=1;piv.forEach((h,i)=>v[h]=mod(-a[i][j]));out.push(v);}return out;}
function jet(u,a,b,ty){
 const S=a+b-2,A=[1,...u.slice(0,a-1)],B=[1,...u.slice(a-1,S)];
 const F=A.flatMap(x=>B.map(y=>x*y));const dF=Array.from({length:S+ty.length},(_,k)=>A.flatMap((x,i)=>B.map((y,j)=>k<a-1?(i===k+1?y:0):k<S?(j===k-a+2?x:0):0)));
 for(let e=0;e<ty.length;e++){const k=ty[e]===0?a-1:0, x=u[S+e],s=u[k];F.push(x,x*s);for(let i=0;i<dF.length;i++)dF[i].push(+(i===S+e),i===S+e?s:i===k?x:0);}
 return [F,dF];
}
const dot=(u,v)=>mod(u.reduce((s,z,i)=>s+z*v[i],0));
const answers=cores.map(C=>{
 const {a,b,base,single}=C,S=a+b-2,Q=S+2,U=a*b;
 const starts=[];
 for(let i=0;i<=single[0].length;i++)for(let j=0;j<=single[1].length;j++){
  const ty=[...Array(i).fill(0),...Array(j).fill(1)],n=i+j,q=Q+n;if(q%2===0)continue;const t=(q-1)/2;
  const marks=[...base.map(x=>[...x,...Array(n).fill(0)]),...[...single[0].slice(0,i),...single[1].slice(0,j)].map((x,e)=>[...x,...Array.from({length:n},(_,k)=>+(e===k))])];
  for(let e=0;e<n;e++)for(let o=0;o<marks.length;o++)if(o!==Q+e&&marks[o][ty[e]===0?a-1:0]===marks[Q+e][ty[e]===0?a-1:0])throw Error("scalar collision");
  const D=marks.map(x=>jet(x,a,b,ty)),F=D.map(x=>x[0]);if(rref(F).r!==q)throw Error("scalar rank");
  const B=D.map(([f,d])=>nullspace([...F,...d]));if(!B.every(x=>x.length===2))throw Error("normal dim");
  const row=B.flatMap((bas,o)=>bas.map(x=>o===0?[...x,...x]:o<=t?[...x,...Array(x.length).fill(0)]:[...Array(x.length).fill(0),...x]));
  const E=rref(row); if(E.r!==2*q)throw Error("mixed rank"); const det=rref(row.map(x=>E.piv.map(i=>x[i]))).d;
  if(!det)throw Error("mixed det");
  starts.push({i,j,q,rank:E.r,det});
 }
 const pole=C.clusters.map(({t,v})=>{
    const k=t===0?a-1:0,F=base.map(x=>jet(x,a,b,[])[0]),J=v.map(x=>jet(x,a,b,[]));
    if(!v.every(x=>x[k]===v[0][k]))throw Error("pole fiber");
    const N=J.map(([f,d])=>nullspace([...F,f,...d.filter((_,j)=>j!==k)]));if(!N.every(x=>x.length===2))throw Error("pole nullity");
    return [[0,1],[2,3]].map(g=>rref(g.flatMap(i=>N[i].map(x=>J.map(([f],j)=>j===i?0:mod(dot(x,f)*inv[mod(i-j)]))))).d);
 });
 return {a,b,starts,pole};
});
const expected=[{"a":4,"b":4,"starts":[{"i":0,"j":1,"q":9,"rank":18,"det":183},{"i":0,"j":3,"q":11,"rank":22,"det":92},{"i":1,"j":0,"q":9,"rank":18,"det":134},{"i":1,"j":2,"q":11,"rank":22,"det":125},{"i":2,"j":1,"q":11,"rank":22,"det":44},{"i":2,"j":3,"q":13,"rank":26,"det":30},{"i":3,"j":0,"q":11,"rank":22,"det":29},{"i":3,"j":2,"q":13,"rank":26,"det":182}],"pole":[[209,18],[72,97]]},{"a":3,"b":6,"starts":[{"i":0,"j":0,"q":9,"rank":18,"det":8},{"i":0,"j":2,"q":11,"rank":22,"det":238}],"pole":[[94,178]]}];
if(JSON.stringify(answers)!==JSON.stringify(expected))throw Error("replay mismatch");
console.log(JSON.stringify(answers));
