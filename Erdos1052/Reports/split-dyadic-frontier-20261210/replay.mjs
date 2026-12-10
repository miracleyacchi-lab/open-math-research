function replay(){
 const assert=(x)=>{if(!x)throw Error("check failed")};
 const prime=n=>n>=2&&Array.from({length:Math.max(0,Math.floor(Math.sqrt(n))-1)},(_,i)=>i+2).every(d=>n%d!==0);
 const qs=Array.from({length:997},(_,i)=>i+3).filter(p=>p%2&&prime(p));
 const pow=(a,e,m)=>{let x=1;a%=m;while(e){if(e%2)x=x*a%m;a=a*a%m;e=Math.floor(e/2)}return x};
 let checks=0,hits=0,orders=0;
 for(const b of [2,5,11,17,23,29])for(const l of [5,11,17,23,29])if((b+1)%l)for(let j=1;j<=3;j++)for(const q of qs){
  const m=l**j,A=pow(b,m/l,q);let Q=0;for(let i=0;i<l;i++)Q=(Q+(i%2?-1:1)*pow(A,i,q))%q;
  checks++;if(Q===0){assert(q!==l&&pow(b,m,q)===q-1&&pow(b,m/l,q)!==q-1);hits++}
 }
 for(const p of qs.slice(0,15))for(const q of qs)if(p!==q)for(let e=1;e<=64;e++)if(pow(p,e,q)===q-1){
  let t=0,k=e;while(k%2===0){t++;k/=2}assert((q-1)%2**(t+1)===0);orders++;
 }
 for(let a=37;a<=250;a++){
  const A=2n**BigInt(a),d=2n**35n,u=2n**37n;
  assert((2n*d-1n)*u*(A+1n)<2n*A*d*(u-1n));
 }
 return {checks,hits,orders,margins:214};
}
console.log(JSON.stringify(replay()));
