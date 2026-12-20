'use strict';
const prime=n=>{if(n<2n)return false;if(n===2n)return true;if(n%2n===0n)return false;for(let d=3n;d*d<=n;d+=2n)if(n%d===0n)return false;return true;};
function tree(C){const H=4n*C,seen=new Set(),queue=[];let edges=0, ymax=4n*C+1n;
  function add(p,d){const key=String(p)+":"+String(d);if(!seen.has(key)){seen.add(key);queue.push([p,d]);if(p>ymax)ymax=p;}}
  for(let p=3n;p<=4n*C+1n;p+=2n)if(prime(p))for(let d=1n;d<=H;d++)add(p,d);
  for(let i=0;i<queue.length;i++){const [p,d]=queue[i];for(let e=1n;e<=H;e++){if((C+e)%d!==0n)continue;const m=(C+e)/d;if(m<2n)continue;const q=m*p-1n;if(prime(q)){edges++;add(q,e);}}}
  return [seen.size,edges,Number(ymax)];}
const rows={};for(let C=1;C<=6;C++){rows[C]=tree(BigInt(C));console.log(C,...rows[C]);}
if(JSON.stringify(Object.values(rows))!==JSON.stringify([[10,4,19],[40,20,73],[91,46,601],[148,75,1009],[253,147,21661],[330,182,6397]]))throw Error('tree mismatch');
let ps=[];for(let p=3n;p<=200n;p+=2n)if(prime(p))ps.push(p);
let chains=0,checked=0;function visit(p,N){chains++;for(let A=2n;A<=6n;A++)for(let B=1n;B<A;B++){let d=A*p-B*N;if(d>0n){const D=2n*A*(4n*A*BigInt(rows[Number(A)][2])+1n);if(d*D<A*p)throw Error('gap');checked++;}}for(let m=2n;m*p-1n<=200n;m++){let q=m*p-1n;if(prime(q))visit(q,N*m);}}
for(const p of ps)visit(p,p+1n);console.log('finite rays',chains,'gap checks',checked);
