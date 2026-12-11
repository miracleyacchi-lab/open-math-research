// Exact finite regression (not proof of the sieve theorem).
function replay(){
 let C={affine_evaluations:0,cut_checks:0,forests:0,known:0,paths:0,words:0};
 function ok(x){if(!x)throw Error("regression failure")}
 function isprime(n){if(n<2)return false;for(let j=2;j*j<=n;j++)if(n%j===0)return false;return true}
 let P=Array.from({length:2497},(_,i)=>i+3).filter(isprime);
 function words(w,M,d){if(d===0){
  let A=[1],B=[0];for(let m of w){A.push(A[A.length-1]*m);B.push(B[B.length-1]*m+1)}
  for(let i=0;i<A.length;i++){ok(B[i]>=0&&B[i]<A[i]);for(let j=i+1;j<A.length;j++)ok(A[i]*B[j]>A[j]*B[i])}
  for(let q of [3,7,11,29]){let m=1,y=q;for(let i=0;i<w.length;i++){m*=w[i];y=w[i]*y-1;ok(y===A[i+1]*q-B[i+1]&&y-1>=m*(q-1))}C.affine_evaluations++}
  C.words++;return
 }for(let m=2;m<=M;m+=2)words([...w,m],Math.floor(M/m),d-1)}
 for(let d=1;d<=4;d++)words([],256,d);
 function check(edges){
  let ch=new Map(), used=new Set();
  for(let [p,q] of edges){ok(!used.has(q)&&p>q&&(p+1)%q===0);used.add(q);if(!ch.has(p))ch.set(p,[]);ch.get(p).push(q)}
  let census=new Map();
  function visit(top,p,d,M){for(let q of ch.get(p)||[]){let r=d+1,m=M*(p+1)/q;ok(Number.isInteger(m)&&top-1>=m*(q-1));if(!census.has(r))census.set(r,[]);census.get(r).push([top,q,m]);visit(top,q,r,m)}}
  for(let p of ch.keys())visit(p,p,0,1);
  for(let X of [4,8,16,32,64,128,256,512,1024,2048])for(let [d,paths] of census){
   let ss=paths.filter(([p])=>X<p&&p<=2*X);ok(new Set(ss.map(x=>x[1])).size===ss.length);ok(ss.length*2**d<=3*X);
   for(let Z of [2,3,5,8,16,32]){ok(ss.filter(x=>x[1]*Z<=X).length<=Math.floor(X/Z));ok(ss.filter(x=>x[1]*Z>X).every(x=>x[2]<3*Z));C.cut_checks++}
  }
  for(let paths of census.values())C.paths+=paths.length;C.forests++;
 }
 const known=[[[2,1],[3,1]],[[2,2],[3,1],[5,1]],[[2,1],[3,2],[5,1]],[[2,6],[3,1],[5,1],[7,1],[13,1]],[[2,18],[3,1],[5,4],[7,1],[11,1],[13,1],[19,1],[37,1],[79,1],[109,1],[157,1],[313,1]]];
 for(let f of known){let a=1n,b=2n;for(let [p,e] of f){let z=BigInt(p)**BigInt(e);a*=z+1n;b*=z}ok(a===b);let o=f.filter(([p,e])=>p>2&&e===1).map(([p])=>p);let ed=[];for(let p of o)for(let q of o)if((p+1)%q===0)ed.push([p,q]);check(ed);C.known++}
 for(let s=0;s<16;s++){let ed=[];for(let q of P){let par=P.filter(p=>p>q&&(p+1)%q===0);if(par.length)ed.push([par[(s+q)%par.length],q])}check(ed)}
 return C;
}
const a=replay(),b=replay();if(JSON.stringify(a)!==JSON.stringify(b))throw Error("nonreproducible");console.log(JSON.stringify(a));
