function divisors(n){let a=[];for(let i=1;i<=n;i++)if(n%i===0)a.push(i);return a;}
function omega(n){let k=0;for(let p=2;p<=n;p++){if(n%p===0){k++;while(n%p===0)n/=p;}}return k;}
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
// Independent exact recursive cyclotomic division at the numerical argument.
function packet(d,j,v){let memo=new Map();let a=2**v*3**(j-1);for(let z of divisors(d)){let x=2n**BigInt(a*z);let q=x*x-x+1n;for(let y of divisors(z)){if(y===z)continue;let w=memo.get(y);if(q%w!==0n)throw Error('division');q/=w;}memo.set(z,q);}return memo.get(d);}
let count=0;
for(let d=2;d<130;d++){
 if(gcd(d,6)!==1||omega(d)%2===0)continue;
 let rad=1;for(let p of divisors(d).slice(1)){if(omega(p)===1&&!divisors(p).slice(1,-1).length)rad*=p;}
 for(let v=1;v<=3;v++)for(let j=1;j<=3;j++){
  let t=2**v*3**(j-1)*(d/rad),q=packet(d,j,v);
  if(q%(2n**BigInt(t+2))!==1n+2n**BigInt(t)||q%5n!==1n)throw Error('residue');
  for(let i=0;i<t-1;i++){if(q%4n!==1n||q%5n!==1n)throw Error('chain');q=(q+1n)/2n;}
  if(q%8n!==3n||q%5n!==1n)throw Error('end');count++;
 }
}
console.log('exact recursive packet and forced chain cases:',count);
