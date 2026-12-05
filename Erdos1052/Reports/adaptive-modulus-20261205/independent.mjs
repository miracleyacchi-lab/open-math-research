// Independent constructive residue representation and direct Cartesian counts.
const prime=n=>n>=2&&Array.from({length:Math.floor(Math.sqrt(n))-1},(_,i)=>i+2).every(d=>n%d!==0);
const primes=Array.from({length:227},(_,i)=>i+3).filter(prime);
function mul(x,y,l){return x*y%l;}
function pow(x,n,l){let r=1;for(let i=0;i<n;i++)r=mul(r,x,l);return r;}
function add(a,i,v){a[i]+=v;}
function prod(xs){return xs.reduce((a,b)=>a*BigInt(b),1n);}
let c={generators:0,representations:0,cycle_controls:0,all_target_bounds:0,profiles:0,cartesian_cells:0,parity_profiles:0};
for(let l of primes.filter(p=>p>=5)){
  let small=primes.filter(p=>p<l),Q=[1],seen=new Map([[1,[]]]);
  for(let i=0;i<Q.length;i++)for(let p of small){let y=mul(Q[i],p,l);if(!seen.has(y)){seen.set(y,[...seen.get(Q[i]),p]);Q.push(y)}}
  if(Q.length!==l-1)throw Error('generator');
  for(let [x,word] of seen){if(word.reduce((a,p)=>mul(a,p,l),1)!==x)throw Error('word');c.representations++}
  c.generators++;
  for(let p of small)for(let L of [l-1,l,2*l-3,2*l,3*l+5]){
    let histogram=Array(l-1).fill(0);histogram[0]++;for(let i=0;i<L;i++)histogram[i%(l-1)]++;
    if(histogram.some(n=>4*(l-1)*n<L+1))throw Error('axis');c.cycle_controls++;
  }
}
for(let l of [5,7,11,13]){
 let small=primes.filter(p=>p<l),L=small.map((p,i)=>l-1+(i%3));
 let h=Array(l).fill(0n);function visit(i,x){if(i===L.length){add(h,x,1n);c.cartesian_cells++;return}visit(i+1,x);for(let j=0;j<L[i];j++)visit(i+1,mul(x,pow(small[i],j,l),l));}visit(0,1);
 let G=prod(L.map(x=>x+1));if(h.reduce((a,b)=>a+b,0n)!==G)throw Error('mass');let C=BigInt(4*(l-1))**BigInt(L.length);
 for(let x=1;x<l;x++){if(h[x]*C<G)throw Error('bound');c.all_target_bounds++}c.profiles++;
}
// Derive positive-leading count by recurrence, rather than the signed product formula.
for(let r=2;r<=20;r++)for(let t=1;t<=200;t++){
 let L=Array.from({length:r},(_,i)=>1+((t*17+i*i*29+i*t*3)%1000));
 let plus=1n,minus=0n;for(let l of L){let z=BigInt(l);[plus,minus]=[plus+z*minus,minus+z*plus]}
 let G=prod(L.map(x=>x+1));if(plus+minus!==G)throw Error('parity mass');
 if(r%2===0){if(2n*plus<G)throw Error('even')}
 else if(G**BigInt(r-1)>plus**BigInt(r))throw Error('odd');
 if(G>plus*BigInt(Math.min(...L)+1))throw Error('pair');c.parity_profiles++;
}
console.log(JSON.stringify(c,null,2));
