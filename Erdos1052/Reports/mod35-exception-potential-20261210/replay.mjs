function replay(){
  const assert=(x)=>{if(!x)throw Error("certificate failed")};
  const R=[1,2,3,4,6,8,9,11,12,13,16,17,18,19,22,23,24,26,27,29,31,32,33,34];
  const V=[1,2,4,0,0,6,0,1,1,0,1,2,3,0,2,5,0,1,0,0,1,2,2,0];
  const d=new Map(R.map((x,i)=>[x,V[i]])),W=[2,8,12,17,22,27,32];
  const step=(x,m)=>(m*x-1)%35;
  assert(R.length===24&&R.every(x=>x%5!==0&&x%7!==0));
  let transitions=0;
  for(const x of R)for(const m of W){const y=step(x,m);if(d.has(y)){assert(d.get(y)>=d.get(x)+Number(m===8));transitions++;}}
  const move=(S,labels)=>new Set([...S].flatMap(x=>labels.map(m=>step(x,m))).filter(y=>d.has(y)));
  function close(S){for(;;){const T=new Set([...S,...move(S,W.filter(x=>x!==8))]);if(T.size===S.size)return T;S=T;}}
  let S=new Set(R),sizes=[S.size];for(let i=0;i<7;i++){S=close(move(close(S),[8]));sizes.push(S.size);}
  assert(JSON.stringify(sizes)==="[24,15,9,4,3,2,1,0]");
  const phi=p=>p===5?6:p===7?0:d.get(p%35);
  const prime=n=>{if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true};
  let small=0;for(const p of [3,5,7])for(const m of [2,8])if(prime(m*p-1)){assert(phi(m*p-1)>=phi(p)+Number(m===8));small++;}
  const val3=n=>{let k=0;while(n%3n===0n){n/=3n;k++;}return k;};
  const examples=[[[2,1],[3,1]],[[2,2],[3,1],[5,1]],[[2,1],[3,2],[5,1]],[[2,6],[3,1],[5,1],[7,1],[13,1]],[[2,18],[3,1],[5,4],[7,1],[11,1],[13,1],[19,1],[37,1],[79,1],[109,1],[157,1],[313,1]]];
  const rows=[];
  for(const E of examples){
    const n=E.reduce((z,[p,e])=>z*BigInt(p)**BigInt(e),1n);
    assert(E.every(([p])=>prime(p))&&E.reduce((z,[p,e])=>z*(BigInt(p)**BigInt(e)+1n),1n)===2n*n);
    const P=E.filter(([p,e])=>p!==2&&e===1).map(([p])=>p);
    const C=P.map(p=>P.filter(q=>(p+1)%q===0)),M=C.map((c,i)=>(P[i]+1)/c.reduce((z,q)=>z*q,1));
    assert(P.every(q=>C.filter(c=>c.includes(q)).length<=1));
    const L=C.filter(c=>!c.length).length,B=C.filter(c=>c.length>=2).length,R=P.length-C.reduce((z,c)=>z+c.length,0);
    const K=C.filter((c,i)=>c.length&&M[i]!==2).length,T=C.filter((c,i)=>c.length===1&&M[i]%3===2&&M[i]!==2&&M[i]!==8).length;
    const C3=C.filter((c,i)=>c.length===1&&M[i]%3!==2).length,U8=C.filter((c,i)=>c.length===1&&M[i]===8).length;
    const b3=(E.find(([p])=>p===3)?.[1]??0)-E.filter(([p])=>!P.includes(p)).reduce((z,[p,e])=>z+val3(BigInt(p)**BigInt(e)+1n),0);
    assert(b3===P.reduce((z,p)=>z+val3(BigInt(p+1)),0));
    assert(B<=L-R&&C3<=2*P.filter(p=>p%3===2).length&&P.filter(p=>p%3===2).length<=b3);
    assert(U8<=6*(L+B+T+C3)&&K<=13*L-7*R+7*T+14*b3);
    rows.push([n.toString(),L,R,B,K,T,b3,C3,U8]);
  }
  return {transitions,small,reachability:sizes,known_rows:rows};
}
console.log(JSON.stringify(replay()));
