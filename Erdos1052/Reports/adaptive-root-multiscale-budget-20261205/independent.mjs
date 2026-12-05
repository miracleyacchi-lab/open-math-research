/* Independent exact arithmetic regression; no full forest or H2 proof by testing. */
function runAudit(){
  function chk(ok,msg){if(!ok)throw new Error(msg)}
  const pw=(x,k)=>BigInt(x)**BigInt(k);
  function opt(n,M,B,k){
    const z=n*M;let Q=1n;
    while(B*pw(Q+1n,k+1)<=z)Q++;
    if(z<B){chk(Q===1n&&z+B<2n*B,"low branch");return Q}
    chk(B*pw(Q,k+1)<=z&&B*pw(Q+1n,k+1)>z,"floor");
    chk(pw(z+B*pw(Q,k+1),k+1)<=pw(3,k+1)*B*pw(z,k)*pw(Q,k+1),"opt bound");
    return Q
  }
  let counts={optimal_profiles:0,threshold_profiles:0,group_identities:0,group_partitions:0,normalization_checks:0,formal_divisor_profiles:0};
  for(let n=1;n<=31;n++)for(let M=0;M<=7;M++)for(let B=1;B<=12;B++)for(let k=(M?1:0);k<=Math.min(4,M);k++){
    opt(BigInt(n),BigInt(M),BigInt(B),k);counts.optimal_profiles++;
  }
  for(let n=1;n<=24;n++)for(let T=1;T<=n;T++)for(let C=1;C<=8;C++){
    for(let M=0;M<=C;M++)for(let B of [1,T*C,Math.max(1,T*C-1)])for(let k=M?1:0;k<=Math.min(M,3);k++){
      let N=BigInt(n),m=BigInt(M),b=BigInt(B),c=BigInt(C),t=BigInt(T),Q=opt(N,m,b,k);
      chk(pw(N*m+b*pw(Q,k+1),k+1)<=pw(3n*c,k+1)*t*pw(N,k)*pw(Q,k+1),"threshold");
      counts.threshold_profiles++;
    }
  }
  function fac(n){const f=[];for(let q=3;q*q<=n;q+=2){let j=0;while(n%q===0){n/=q;j++}if(j)f.push([q,j])}if(n>1)f.push([n,1]);return f}
  const cart=axes=>axes.reduce((a,b)=>a.flatMap(x=>b.map(y=>[...x,y])),[[]]);
  const divs=n=>{let a=[];for(let i=1;i<=n;i+=2)if(n%i===0)a.push(i);return a}
  const prod=xs=>xs.reduce((a,b)=>a*b,1n);
  const memo=new Map();
  function cyc(beta,b,d){
    const key=[beta,b,d].join(",");if(memo.has(key))return memo.get(key);
    const den=prod(divs(d).filter(x=>x<d).map(x=>cyc(beta,b,x))),num=pw(beta,b*d)+1n;
    chk(num%den===0n,"integer quotient");const v=num/den;memo.set(key,v);return v;
  }
  for(let u=1;u<=49;u+=2){
    const fs=fac(u),ds=divs(u);
    for(const cuts of cart(fs.map(([q,j])=>Array.from({length:j+1},(_,i)=>i)))){
      const axes=fs.map(([q,j],k)=>{const c=cuts[k];return [{es:Array.from({length:c+1},(_,i)=>i),m:q**c,r:1},...Array.from({length:j-c},(_,i)=>({es:[c+i+1],m:q**(c+i),r:q}))]});
      const seen=[];
      for(const cell of cart(axes)){
        const dlist=cart(cell.map(x=>x.es)).map(es=>es.reduce((a,b,k)=>a*fs[k][0]**b,1));seen.push(...dlist);
        const m=cell.reduce((a,b)=>a*b.m,1),R=cell.reduce((a,b)=>a*b.r,1),ph=fac(R).reduce((a,[q,j])=>a*(q-1)*q**(j-1),1);
        for(const beta of [2,5])for(const b of [1,2]){
          const v=cyc(beta,b*m,R);
          chk(prod(dlist.map(d=>cyc(beta,b,d)))===v,"group identity");
          const B=pw(beta,b*m*ph);
          chk(beta===5?4n*v>=3n*B:3n*v>B,"normalization");
          counts.group_identities++;counts.normalization_checks++;
        }
      }
      chk(seen.sort((a,b)=>a-b).join(",")===ds.join(","),"partition");counts.group_partitions++;
    }
  }
  const ps=[3,5,7];
  for(const js of cart(ps.map(()=>[0,1,2,3,4])))for(const zs of cart(ps.map(()=>[2n,3n,5n,7n]))){
    let lhs=0n;
    for(const es of cart(js.map(j=>Array.from({length:j+1},(_,i)=>i)))){
      lhs+=prod(es.map((i,k)=>i===0?BigInt(ps[k]):BigInt(ps[k]-1)*pw(zs[k],i)));
    }
    let rhs=prod(js.map((j,k)=>BigInt(ps[k])+BigInt(ps[k]-1)*Array.from({length:j},(_,i)=>pw(zs[k],i+1)).reduce((a,b)=>a+b,0n)));
    chk(lhs===rhs,"formal divisor sum");counts.formal_divisor_profiles++;
  }
  return counts
}
const a=runAudit(),b=runAudit();if(JSON.stringify(a)!==JSON.stringify(b))throw Error('nonreproducible');console.log(JSON.stringify({counts:a,replayEqual:true},null,2));
