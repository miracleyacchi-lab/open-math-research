// Independent direct orbit calculation for finite affine and multiplicative maps.
let profiles=0, subsets=0, returns=0;
for (const p of [3,5,7,11]) for(const kind of ['affine','multiplicative']){
  const d=kind==='affine'?p:p-1, start=kind==='affine'?0:1;
  for(let seed=1;seed<=40;seed++){
    let state=seed, rand=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return 1+state%(p-1)};
    let w=[rand()], ts=[1];
    for(let i=1;i<d;i++){let bridge=[rand()]; if(i%2===0)bridge.push(rand());ts.push(w.length+bridge.length); w=[...w,...bridge,...w];}
    let run=(t,x)=>{for(let i=0;i<t;i++)x=(w[i]*x-(kind==='affine'?1:0)+p)%p;return x};
    // Enumerate every finite sum independently, not via partial group products.
    let hit=false;
    for(let mask=1;mask<2**d;mask++){
      let sum=0,x=start;
      for(let i=d-1;i>=0;i--)if(mask&(1<<i)){sum+=ts[i];x=run(ts[i],x);}
      let y=run(sum,start);if(y!==x)throw Error('product');
      if(y===start)hit=true;subsets++;
    }
    if(!hit)throw Error('no return');profiles++;returns++;
  }
}
console.log(JSON.stringify({profiles,subsets,returns}));
// Different exact implementation: cross multiply the un-reduced products.
let prefixChecks=0;
for(const rows of [[[2,1],[3,1]],[[2,2],[3,1],[5,1]],[[2,1],[3,2],[5,1]],[[2,6],[3,1],[5,1],[7,1],[13,1]],[[2,18],[3,1],[5,4],[7,1],[11,1],[13,1],[19,1],[37,1],[79,1],[109,1],[157,1],[313,1]]]){
  let z=rows.map(([p,e])=>BigInt(p)**BigInt(e));let sup=rows.map(([p,e],i)=>z.map((v,j)=>(v+1n)%BigInt(p)===0n?j:-1).filter(j=>j>=0));
  let U=rows.map((r,i)=>i).filter(i=>rows[i][0]!==2&&sup[i].length===1);
  let k=rows.length-1-U.length,L=U.filter(i=>!U.some(j=>sup[j][0]===i)).length;
  let C=BigInt(2*L+k+1);z.sort((a,b)=>a<b?-1:a>b?1:0);let A=1n,B=1n;
  for(let i=0;i<z.length;i++){
    let x=z[i],prev=i?z[i-1]:1n,margin=2n*B-A;
    if(margin<=0n||margin*(prev+1n)**BigInt(i)<A)throw Error('gap');
    let sn=0n,sd=1n;for(let v of z.slice(i)){sn=sn*(v+1n)+sd;sd*=v+1n;}
    if(sn*(x-1n)>C*sd||x>1n+2n*C*(prev+1n)**BigInt(i))throw Error('tail');
    A*=x+1n;B*=x;prefixChecks++;
  }
  if(A!==2n*B)throw Error('not UPN');
}
console.log(JSON.stringify({prefixChecks}));
