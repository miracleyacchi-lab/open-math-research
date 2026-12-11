function check(){
 const assert=x=>{if(!x)throw Error("arithmetic regression failed")};
 const prime=n=>n>=2&&(()=>{for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true})();
 const P=Array.from({length:2998},(_,i)=>i+3).filter(prime);
 let edges=0,branch=0,split=0,roots=0;
 for(let j=1;j<=16;j++){
  const C=new Map();
  for(const q of P){let ps=[];for(let p=2*q-1;p<=3000;p+=2*q)if(prime(p))ps.push(p);
   if(ps.length){const p=ps[(j*q+j*j)%ps.length];if(!C.has(p))C.set(p,[]);C.get(p).push(q);edges++;}}
  for(const [p,S] of C){let z=2n;for(const q of S)z*=BigInt(q);assert(BigInt(p+1)%z===0n);}
  for(const X of [3,7,15,31,63,127,255,511,1023,2047,4095]){
   for(let r=2;r<=6;r++){const S=[...C].filter(([p,v])=>p<=X&&v.length>=r).map(([p,v])=>Math.min(...v));assert(new Set(S).size===S.length);assert(2n*BigInt(S.length)**BigInt(r)<=BigInt(X+1));for(const q of S)assert(2n*BigInt(q)**BigInt(r)<=BigInt(X+1));branch++}
   for(const Z of [2,3,5,8,16,32]){let small=0;for(const [p,S] of C)if(X<p&&p<=2*X)for(const q of S){if(q*Z<=X)small++;else assert(p+1<=3*Z*q)}assert(small<=Math.floor(X/Z));split++}
  }
 }
 for(let A=2;A<=100;A+=2)for(const q of [...P.slice(0,30),2]){let c=0;for(let v=0;v<q;v++)if(v===0||(A*v-1)%q===0)c++;assert(c===(A%q===0?1:2)&&c<q);roots++}
 return {edges,branch,split,roots};
}
console.log(JSON.stringify(check()));
