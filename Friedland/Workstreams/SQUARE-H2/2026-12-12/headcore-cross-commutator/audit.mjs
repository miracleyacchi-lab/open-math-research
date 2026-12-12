// Exact external audit; no Lean verification claimed. Run with node audit.mjs [repo root].
import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
function audit(s){
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  const a=11,q=69,h=6,p=1009,n=q*a*(a+2*(h+2));
  const codes=[...s.matchAll(/#\[\s*([\d,\s-]*)\]/g)].map(m=>m[1].trim().split(",").map(BigInt));
  assert(codes.length===7,"code groups");
  const pure=[];for(let v of codes.slice(1).flat()){for(let i=0;i<128&&pure.length<n;i++){pure.push(Number(v%1024n));v/=1024n}assert(v===0n,"padding")}
  assert(pure.length===n&&pure.every(x=>x<p),"input range");
  const g=Array.from({length:q},(_,b)=>Array.from({length:a},(_,t)=>pure.slice((b*a+t)*27,(b*a+t+1)*27)));
  const iv=new Int32Array(p);iv[1]=1;for(let i=2;i<p;i++)iv[i]=(p-Math.floor(p/i)*iv[p%i]%p)%p;
  const mod=x=>(x%p+p)%p;
  const mul=(A,B)=>A.map(row=>B[0].map((_,j)=>mod(row.reduce((s,v,k)=>s+v*B[k][j],0))));
  function elim(A,invert=false){
    const n=A.length,M=A.map((u,i)=>invert?[...u,...Array.from({length:n},(_,j)=>+(i===j))]:[...u]);let det=1;
    for(let k=0;k<n;k++){let i=k;while(i<n&&!M[i][k])i++;if(i===n)return {det:0};
      if(i!==k){[M[i],M[k]]=[M[k],M[i]];det=mod(-det)}
      const u=M[k],v=u[k];det=mod(det*v);let f=iv[v];for(let j=k;j<u.length;j++)u[j]=mod(u[j]*f);
      for(let i=invert?0:k+1;i<n;i++)if(i!==k){let w=M[i],z=w[k];if(z)for(let j=k;j<u.length;j++)w[j]=mod(w[j]-z*u[j]);}
    }return {det,inverse:invert?M.map(x=>x.slice(n)):null};
  }
  const P=[],Q=[],detsY=[],detsZ=[];
  for(let b=0;b<q;b++){
    const X=g[b].map(x=>x.slice(0,a)),I=elim(X,true);assert(I.det!==0,"X "+b);
    assert(mul(I.inverse,X).every((r,i)=>r.every((v,j)=>v===+(i===j))),"inverse");
    for(let [start,ops,dets] of [[a,P,detsY],[a+h+2,Q,detsZ]]){
      const B0=X.map((row,t)=>row.map(v=>mod(v*g[b][t][start])));
      const B1=X.map((row,t)=>row.map(v=>mod(v*g[b][t][start+1])));
      const z=elim(B0,true);assert(z.det!==0,"coordinate pivot "+b);
      const op=mul(z.inverse,B1);assert(mul(B0,op).every((r,i)=>r.every((v,j)=>v===B1[i][j])),"bridge");
      ops.push(op);dets.push(z.det);
    }
  }
  let sum=0,commSum=0,checks=0;
  for(let b=0;b<q;b++)for(let c=0;c<q;c++)if(b!==c){
    const U=mul(P[b],Q[c]),V=mul(Q[c],P[b]);
    const d=elim(U.map((r,i)=>r.map((v,j)=>mod(v-V[i][j])))).det;
    assert(d!==0,"commutator "+b+","+c);commSum=mod(commSum+d);
    const A=Array.from({length:4*a},(_,u)=>{const t=u>>2,arm=u%4,row=g[arm<2?b:c][t];
      return Array.from({length:4*a},(_,j)=>{const i=j>>2,y=(j>>1)%2,z=j%2;
        return mod(arm<2?(z===arm?row[i]*row[a+y]:0):(y===arm-2?row[i]*row[a+h+2+z]:0));});});
    const full=elim(A).det;assert(full!==0,"original "+b+","+c);
    sum=mod(sum+full);checks++;
  }
  return {groups:q,pivots:2*q,pairs:checks,originalDimension:4*a,reducedDimension:a,originalDetSum:sum,commutatorDetSum:commSum};
}
const b=readFileSync(join(process.argv[2]??'.',"ResearchVerification/Friedland/SquareH2/HeadCoreAnchor11_144Input.lean"));
if(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!=="db284ad8af59c88e7e7137d23cf1c8261eabe882")throw Error('source blob mismatch');
const r=audit(b.toString('utf8'));
if(JSON.stringify(r)!=="{\"groups\":69,\"pivots\":138,\"pairs\":4692,\"originalDimension\":44,\"reducedDimension\":11,\"originalDetSum\":383,\"commutatorDetSum\":855}")throw Error('result mismatch');
console.log(JSON.stringify(r));
