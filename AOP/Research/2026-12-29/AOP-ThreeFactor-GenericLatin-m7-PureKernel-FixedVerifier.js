// Exact single-format generic-node full-Latin pure-kernel witness (not secant rank).
// All arithmetic in prime F_1009 uses exact Number integers < 3*1009^2.
const prime=1009,m=7,complement=[3,3,2],dims=[5,5,6];
const nodes=[[2,7,14,29,53,97,123],[3,11,19,37,67,109,183],[5,13,23,41,71,113,197]];
const mod=(x,p=prime)=>((x%p)+p)%p;
function assert(c,msg){if(!c)throw Error(msg);}
function pow(a,n){let y=1;while(n){if(n%2)y=mod(y*a);a=mod(a*a);n=Math.floor(n/2);}return y;}
function inverse(a){assert(a!==0,"zero inverse");return pow(a,prime-2);}
function rootPolynomial(roots){let p=[1];for(const z of roots){let r=Array(p.length+1).fill(0);for(let j=0;j<p.length;j++){r[j]=mod(r[j]-z*p[j]);r[j+1]=mod(r[j+1]+p[j]);}p=r;}return p;}
function evalPolynomial(p,x){let y=0;for(let j=p.length-1;j>=0;j--)y=mod(y*x+p[j]);return y;}
function tensor(v){let a=[];for(const x of v[0])for(const y of v[1])for(const z of v[2])a.push(mod(mod(x*y)*z));return a;}
function rankMinor(A){const B=A.map(r=>r.slice()),ids=A.map((_,i)=>i),rows=[],cols=[],pivots=[];let n=0,det=1;
for(let c=0;c<B[0].length&&n<B.length;c++){let j=n;while(j<B.length&&B[j][c]===0)j++;if(j===B.length)continue;
[B[n],B[j]]=[B[j],B[n]];[ids[n],ids[j]]=[ids[j],ids[n]];
let p=B[n][c];det=mod(det*p);rows.push(ids[n]);cols.push(c);pivots.push(p);
let iv=inverse(p);for(let k=c;k<B[n].length;k++)B[n][k]=mod(B[n][k]*iv);
for(let j=n+1;j<B.length;j++){let u=B[j][c];if(u!==0)for(let k=c;k<B[j].length;k++)B[j][k]=mod(B[j][k]-u*B[n][k]);}n++;}
return {rank:n,rows,cols,pivots,det};
}
function determinant(A){let B=A.map(x=>x.slice()),det=1;for(let c=0;c<B.length;c++){let j=c;while(j<B.length&&B[j][c]===0)j++;if(j===B.length)return 0;if(j!==c){[B[j],B[c]]=[B[c],B[j]];det=mod(-det);}let p=B[c][c];det=mod(det*p);let iv=inverse(p);for(let j=c+1;j<B.length;j++){let u=mod(B[j][c]*iv);for(let k=c;k<B.length;k++)B[j][k]=mod(B[j][k]-u*B[c][k]);}}return det;}
function verifyMinor(A,M){assert(M.rows.length===M.rank&&M.cols.length===M.rank,"minor lengths");let d=determinant(M.rows.map(r=>M.cols.map(c=>A[r][c])));assert(d===M.det&&d!==0,"determinant mismatch");}
for(const ns of nodes)assert(ns.length===m&&new Set(ns.map(x=>mod(x))).size===m,"nodes distinct");
const L=[],tupleLabels=[];for(let x=0;x<m;x++)for(let y=0;y<m;y++){let z=mod(x+y,m);tupleLabels.push([x,y,z]);L.push(tensor(dims.map((n,i)=>Array.from({length:n},(_,k)=>pow(nodes[i][[x,y,z][i]],k)))));}
const LR=rankMinor(L);assert(LR.rank===49,"eval rank");verifyMinor(L,LR);
const coverLabels=[],covers=[],A=[],seen=new Set();let trueZeros=0;
for(let d=1;d<m;d++)for(let x=0;x<m;x++)for(let y=0;y<m;y++){
 const omit=[Array.from({length:complement[0]},(_,i)=>mod(x+d*i,m)),Array.from({length:complement[1]},(_,i)=>mod(y+d*i,m)),Array.from({length:complement[2]},(_,i)=>mod(x+y+d*(complement[0]+complement[1]-1+i),m))];
 const rootIdx=omit.map(r=>Array.from({length:m},(_,i)=>i).filter(i=>!r.includes(i)));
 const key=rootIdx.map(r=>r.join(",")).join(";");if(seen.has(key))continue;seen.add(key);
 const polies=rootIdx.map((r,i)=>rootPolynomial(r.map(s=>nodes[i][s])));
 assert(polies.every((p,i)=>p.length===dims[i]),"degrees");
 for(const t of tupleLabels){assert(rootIdx.some((r,i)=>r.includes(t[i])),"literal root cover");let value=1;for(let i=0;i<3;i++)value=mod(value*evalPolynomial(polies[i],nodes[i][t[i]]));assert(value===0,"nonzero product");trueZeros++;}
 let row=tensor(polies);for(const e of L){let dot=0;for(let j=0;j<e.length;j++)dot=mod(dot+e[j]*row[j]);assert(dot===0,"matrix product nonzero");}
 coverLabels.push([d,x,y]);covers.push(rootIdx);A.push(row);
}
const PR=rankMinor(A);assert(A.length===147,"unique covers");assert(PR.rank===101,"pure-span rank");verifyMinor(A,PR);
return {prime,m,dims,complement,nodes,tupleLabels,coverLabels,covers,trueZeros,N:150,q:49,p:101,evaluation:LR,purespan:PR};