// Independent smooth-product truncation audit; exact rational arithmetic.
function replay(){
 const ps=[3n,5n,7n,11n,13n,17n],counts={subsets:0,weights:0,highComplexityTail:0};
 function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
 function r(n,d=1n){let g=gcd(n,d);return[n/g,d/g];}
 function add(a,b){return r(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);}
 function mul(a,b){return r(a[0]*b[0],a[1]*b[1]);}
 function le(a,b){return a[0]*b[1]<=b[0]*a[1];}
 function ok(b){if(!b)throw Error("assertion");}
 for(let mask=0;mask<(1<<ps.length);mask++){
  const R=ps.filter((_,i)=>mask&(1<<i)),W=Array.from({length:R.length+1},()=>[0n,1n]),E=[[1n,1n]];let T=[0n,1n];
  for(const p of R){
   const w=r(1n,p-1n);T=add(T,w);E.push([0n,1n]);
   for(let j=E.length-1;j>=1;j--)E[j]=add(E[j],mul(E[j-1],w));
  }
  function visit(i,M,c){if(i===R.length){W[c]=add(W[c],r(15n,16n*M));return;}for(let e=0;e<4;e++)visit(i+1,M*R[i]**BigInt(e),c+(e?1:0));}
  visit(0,1n,0);
  let term=[1n,1n],bound=[];
  for(let j=0;j<=R.length;j++){if(j)term=mul(mul(term,T),r(1n,BigInt(j)));bound.push(term);ok(le(W[j],E[j])&&le(E[j],bound[j]));counts.weights++;}
  for(let K=0;K<=R.length;K++){let left=[0n,1n],right=[0n,1n];for(let j=K+1;j<=R.length;j++){left=add(left,W[j]);right=add(right,bound[j]);}ok(le(left,right));counts.highComplexityTail++;}
  counts.subsets++;
 }
 return counts;
}
console.log(JSON.stringify(replay()));
