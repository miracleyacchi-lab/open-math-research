// Independent exact cross-product checks of rational endpoints and modular obstructions.
function add(a,b){return [a[0]*b[1]+b[0]*a[1],a[1]*b[1]]}
function lt(a,b){return a[0]*b[1]<b[0]*a[1]}
function assert(c){if(!c)throw Error('assertion')}
for(const [N,j,D] of [[64n,1n,4n],[256n,1n,16n],[256n,2n,16n],[256n,3n,16n]]){
  // lower = 1-1/(2N)-1/(N^2-1); upper = (1-3/(4*2^j))*N/(N-1)+4*N/(3*(D*N-1)).
  const B=4n*(2n**j);
  const U=add([(B-3n)*N,B*(N-1n)],[4n*N,3n*(D*N-1n)]);
  const L=[(2n*N-1n)*(N*N-1n)-2n*N,2n*N*(N*N-1n)];
  assert(lt(U,L)); console.log('PASS endpoint',String(N),String(j),String(D));
}
assert(lt([256n,765n],[127n*4095n-128n,128n*4095n]));
function pm(e,q){let z=1n; for(let i=0;i<e;i++)z=z*2n%q;return z}
assert(pm(10,11n)===1n&&pm(8,11n)===3n&&pm(7,11n)===7n&&pm(2,11n)===4n);
for(let t=4;t<=400;t+=4)assert(pm(t,10n)===6n);
for(let m=6;m<=2000;m+=2){
  if(m%10===6)assert(pm(m+2,11n)===3n);
  if(m%3===0&&m>=8){
    if(m%4===2)assert(pm(m+3,5n)===2n);
    if(m%10===4)assert(pm(m+3,11n)===7n);
    if(m%10===8)assert(pm(m+4,11n)===4n);
  }
}
for(let r=1;r<=4;r++)for(let u=0;u<20;u++){
 let z=1;for(let i=0;i<u;i++)z=z*r%5;
 let seen=false;for(let j=0;j<4;j++){if(z===1)seen=true;z=z*r%5}assert(seen);
}
console.log('PASS modular identities and periods');

// Check residue-state coverage using direct powers modulo 30 rather than separate moduli.
for(let t=3;t<=14;t++)for(const r of [3,5,7,11,13,17,19,23,29,31]){
 let m=1;for(let i=0;i<t;i++)m=m*2%30;
 for(let u=1;u<=20;u++){
  m=m*r%30;let z=m, hit=false;
  for(let j=0;j<(t%2?2:4);j++){
   if(z%3===2||z%5===4||z%10===6||(z%3===0&&[4,8].includes(z%10)))hit=true;
   z=z*r%30;
  }
  assert(hit);
 }
}
console.log('PASS uniform three-step bound residue checks');
