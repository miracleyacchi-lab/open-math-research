// Exact BigInt replay; finite controls, not proof of the general theorem.
function replay(){
 const rows=[];
 for(const q of [3,7,11,13,19,31,127]){
  const M=5*q,S=Array.from({length:M},(_,i)=>i).filter(i=>i%5&&i%q), I=new Map(S.map((x,i)=>[x,i])), E=[];
  for(const x of S)for(let m=0;m<M;m++){const w=m%5===2?0:m%5===3&&m%q===1?1:-1;if(w<0)continue;const y=(m*x-1+M)%M;if(I.has(y))E.push([I.get(x),I.get(y),w]);}
  let z=Array(S.length).fill(0),done=false;
  for(let k=0;k<=S.length;k++){const v=z.slice();for(const [x,y,w] of E)v[y]=Math.max(v[y],z[x]+w);if(v.every((x,i)=>x===z[i])){done=true;break;}z=v;}
  if(!done||Math.max(...z)>q)throw Error("automaton");rows.push([q,S.length,E.length,Math.max(...z)]);
 }
 let margins=0;
 for(let L=0n;L<=50n;L++)for(let D=1n;D<=1000n;D++){const s=16n*(L+1n)*D;if(!(16n*L*D+16n*s*D+s*s<4n*s*s))throw Error("margin");margins++;}
 const known=[[[2,1],[3,1]],[[2,2],[3,1],[5,1]],[[2,1],[3,2],[5,1]],[[2,6],[3,1],[5,1],[7,1],[13,1]],[[2,18],[3,1],[5,4],[7,1],[11,1],[13,1],[19,1],[37,1],[79,1],[109,1],[157,1],[313,1]]];
 let knownChecks=0,forestChecks=0;
 for(const fs of known){const cs=fs.map(([p,e])=>BigInt(p)**BigInt(e));let n=1n,s=1n;for(const c of cs){n*=c;s*=c+1n;}if(s!==2n*n)throw Error("known UPN");
  const P=fs.filter(([p,e])=>p!==2&&e===1).map(([p])=>BigInt(p)),R=fs.filter(([p,e])=>p!==2&&e>1).map(([p,e])=>BigInt(p)**BigInt(e));
  const C=P.map(p=>P.filter(q=>(p+1n)%q===0n));for(const q of P){if(C.filter(c=>c.includes(q)).length>1)throw Error("forest");forestChecks++;}
  const L=BigInt(C.filter(c=>!c.length).length);
  for(let M=3n;M<=400n;M++){let a=0n,b=1n;
   for(const p of P)if(p>M){a=a*p+b;b*=p;}if(a*M>2n*L*b)throw Error("ordinary tail");
   a=0n;b=1n;for(const p of R)if(p>M*M){a=a*p+b;b*=p;}if(a*M>2n*b)throw Error("repeated tail");
   let u=1n,v=1n;for(const p of [...P,...R])if(p<=M){u*=p+1n;v*=p;}if(u>=2n*v)throw Error("gap");
   a=1n;b=cs[0];for(const p of [...P,...R])if(p>M){a=a*p+b;b*=p;}if((2n*v-u)*b>2n*a*v)throw Error("tail product");knownChecks++;
  }
 }
 return {automata:rows,exactMargins:margins,knownPrefixControls:knownChecks,forestControls:forestChecks};
}
const a=replay(),b=replay();if(JSON.stringify(a)!==JSON.stringify(b))throw Error("not reproducible");console.log(JSON.stringify(a));
