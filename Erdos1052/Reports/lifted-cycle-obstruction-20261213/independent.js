// Independent ordinary-doubling replay; no accelerated recurrence used.
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
function val(a,q){let v=0;while(a%q===0n){a/=q;v++;}return v;}
function order(a){if(a===1n)return 1;let x=2n%a,k=1;while(x!==1n){x=2n*x%a;k++;}return k;}
function factors(a){let out=[];for(let q=3n;q*q<=a;q+=2n){if(a%q)continue;let w=0;while(a%q===0n){w++;a/=q;}out.push([q,w]);}if(a>1n)out.push([a,1]);return out;}
let moduli=0,lifts=0,orbits=0,steps=0,smallEven=0;
for(let A=3n;A<=5001n;A+=2n){
 const fs=factors(A);let claims=[];
 for(let [q,w] of fs){if(w<2)continue;let T=A/q**BigInt(w),s=val((1n<<BigInt(order(q)))-1n,q),c=s+val(BigInt(order(T)),q);let l=q===3n?2:1;if(w<c+l)continue;
  let N=q**BigInt(l),M=A/N;if(order(A)!==Number(N)*order(M))throw Error('lift');claims.push([N,M]);lifts++;
 }
 // Check all actual negative-power orbits, plus ALL orbits for lifted denominators.
 let seen=new Set();let starts=claims.length?Array.from({length:Number(A-1n)},(_,i)=>BigInt(i+1)):[A-1n];
 for(let seed of starts){if(gcd(seed,A)!==1n||seen.has(seed))continue;let orb=[],x=seed;
  do{orb.push(x);seen.add(x);x=2n*x%A;}while(x!==seed);
  let odd=orb.map((x,i)=>x%2n?i:-1).filter(i=>i>=0),even=0;
  for(let i=0;i<odd.length;i++){let j=(i+1)%odd.length,dist=(odd[j]-odd[i]+orb.length)%orb.length||orb.length;if(dist%2===0)even++;}
  if(claims.length&&even<3)throw Error('even jumps '+A+' '+seed);
  if(even<=2){smallEven++;for(let [q,w] of fs){let s=val((1n<<BigInt(order(q)))-1n,q),best=0;for(let [r]of fs){if(r!==q)best=Math.max(best,val(r-1n,q));}if(w>s+best+(q===3n?1:0))throw Error('support');}}
  for(let [N,M]of claims){let cnt=new Map();for(let x of orb){let z=x%M;cnt.set(z,(cnt.get(z)||0)+1);}if([...cnt.values()].some(v=>v!==Number(N)))throw Error('coset');}
  orbits++;steps+=orb.length;
 }
 moduli++;
}
console.log(JSON.stringify({moduli,lifts,orbits,steps,smallEven}));
