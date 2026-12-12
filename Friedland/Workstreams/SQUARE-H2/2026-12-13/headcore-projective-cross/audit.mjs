// HeadCore exact determinant reduction; external audit, not Lean evidence.
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
export function audit(source,a,m,h,p){
 const assert=(v,s)=>{if(!v)throw Error(s)};
 const q=(m-h)/2,w=a+2*(h+2),n=q*a*w;
 assert(Number.isInteger(q)&&q>0&&(p===1009||p===1013),'parameters');
 const arrays=[...source.matchAll(/#\[\s*([\d,\s-]*)\]/g)].map(x=>x[1].trim().split(',').map(BigInt));
 let data=[];
 if(source.includes('HeadCoreLiteralCodec.decode')){
  assert(source.includes('decode '+n+' ('),'length mismatch');
  for(let v of arrays.slice(1).flat()){for(let i=0;i<128&&data.length<n;i++){data.push(Number(v%1024n));v/=1024n}assert(v===0n,'padding')}
 }else data=arrays[1].map(Number);
 assert(data.length===n&&data.every(x=>Number.isSafeInteger(x)&&x>=0&&x<1024),'data');
 const g=Array.from({length:q},(_,b)=>Array.from({length:a},(_,t)=>data.slice((b*a+t)*w,(b*a+t+1)*w)));
 const mod=x=>(x%p+p)%p,iv=new Int32Array(p);iv[1]=1;for(let i=2;i<p;i++)iv[i]=mod(-Math.floor(p/i)*iv[p%i]);
 const mul=(A,B)=>A.map(row=>B[0].map((_,j)=>mod(row.reduce((s,v,k)=>s+v*B[k][j],0))));
 function elim(A,invert=false){const n=A.length,M=A.map((u,i)=>invert?[...u.map(mod),...Array.from({length:n},(_,j)=>+(i===j))]:u.map(mod));let det=1;
 for(let k=0;k<n;k++){let i=k;while(i<n&&!M[i][k])i++;if(i===n)return {det:0};if(i!==k){[M[i],M[k]]=[M[k],M[i]];det=mod(-det)}const u=M[k],v=u[k];det=mod(det*v);for(let j=k;j<u.length;j++)u[j]=mod(u[j]*iv[v]);for(let i=invert?0:k+1;i<n;i++)if(i!==k){const w=M[i],z=w[k];if(z)for(let j=k;j<u.length;j++)w[j]=mod(w[j]-z*u[j]);}}
 return {det,inverse:invert?M.map(x=>x.slice(n)):null};}
 const P=[],Q=[];let shifted=0,unsupported=0;
 for(let b=0;b<q;b++){const X=g[b].map(x=>x.slice(0,a));for(const [start,ops] of [[a,P],[a+h+2,Q]]){
  let s=0;while(s<p&&!g[b].every(row=>mod(row[start]+s*row[start+1])!==0))s++;
  if(s===p){ops.push(null);unsupported++;continue;}
  const B0=X.map((row,t)=>row.map(v=>mod(v*(g[b][t][start]+s*g[b][t][start+1])))),B1=X.map((row,t)=>row.map(v=>mod(v*g[b][t][start+1])));
  const E=elim(B0,true);if(!E.det){ops.push(null);unsupported++;continue;}
  const M=mul(E.inverse,B1);assert(mul(B0,M).every((row,i)=>row.every((v,j)=>v===B1[i][j])),'solve');ops.push({s,det:E.det,M});shifted+=+(s!==0);
 }}
 let pairs=0,reduced=0,fullOnly=0,singular=0,detSum=0,zeroPairs=[];
 for(let b=0;b<q;b++)for(let c=0;c<q;c++)if(b!==c){
 const A=Array.from({length:4*a},(_,u)=>{const t=u>>2,arm=u%4,row=g[arm<2?b:c][t];return Array.from({length:4*a},(_,j)=>{const i=j>>2,y=(j>>1)%2,z=j%2;return mod(arm<2?(z===arm?row[i]*row[a+y]:0):(y===arm-2?row[i]*row[a+h+2+z]:0));});});
 const d=elim(A).det;detSum=mod(detSum+d);pairs++;if(!d){singular++;zeroPairs.push([b,c]);}
 if(!P[b]||!Q[c]){fullOnly++;continue}
 const U=mul(P[b].M,Q[c].M),V=mul(Q[c].M,P[b].M),e=elim(U.map((row,i)=>row.map((v,j)=>mod(v-V[i][j])))).det;
 const z=mod(P[b].det*Q[c].det);assert(d===mod((a%2?-1:1)*mod(z*z)*e),'det identity '+b+','+c);reduced++;
 }
 return {a,m,h,p,q,pairs,reduced,fullOnly,shifted,unsupported,singular,detSum,zeroPairs};
}
const cases=[[9,10,4,'72269c1a085eada63d16c4261380830afba098aa',6,6,560,0],[9,70,4,'67589aedcd6656d61cc59be0fc7e4067087b7f7c',1056,0,782,0],[11,45,5,'ed6f736a9e933f354c3f0f1c9a0b45f3e2ea30dd',380,0,646,0],[13,108,6,'7161fce174048019420d2038fdb507bd6eba1d3a',2550,0,976,6]];
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 for(const [a,m,h,sha,pairs,shifted,detSum,singular] of cases){
  const b=readFileSync(join(process.argv[2]??'.',`ResearchVerification/Friedland/SquareH2/HeadCoreAnchor${a}_${m}Input.lean`));
  if(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==sha)throw Error('source blob mismatch');
  const u=audit(b.toString('utf8'),a,m,h,1009);
  if(u.pairs!==pairs||u.reduced!==pairs||u.shifted!==shifted||u.detSum!==detSum||u.singular!==singular)throw Error('1009 regression');
  console.log(JSON.stringify(u));
  if(u.singular){const v=audit(b.toString('utf8'),a,m,h,1013);
   if(v.reduced!==pairs||v.detSum!==823||v.singular!==1||u.zeroPairs.some(([b,c])=>v.zeroPairs.some(([d,e])=>b===d&&c===e)))throw Error('1013 fallback regression');
   console.log(JSON.stringify(v));}
 }
}
