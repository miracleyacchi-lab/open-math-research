// Independent exact replay: derive the minimal gap by division, and use ceiling values for entry.
let o={residual_profiles:0,admissible_profiles:0,entry_profiles:0,entry_hits:0};
for(let b=2;b<=24;b++)for(let r=5;r<=27;r++){
 const x=2n**BigInt(b),y=2n**BigInt(r);
 for(let s=1n;s<512n;s+=2n){
  const a=s*(x+1n)*(y-1n);let z=1n;while(2n*z<=a)z*=2n;
  const d=a-z; o.residual_profiles++;
  if(d===0n)continue;
  const gap=(a/d).toString(2).length;
  if(gap===r){o.admissible_profiles++;if(!(s>1n&&s*(y+4n*x)>=x*y&&3n*s*(x+1n)>=y))throw Error('residual');}
 }
}
for(let r=5;r<=14;r++){
 const q=2n**BigInt(r)-1n;
 for(let c=1n;c<1000n;c+=2n)for(let k=1;k<=2*r;k++){
  const n=2n**BigInt(k),p=c===1n?n+1n:(n+c-1n)/c;
  o.entry_profiles++;
  if(c%q!==0n&&c*(p+1n)%q===0n){o.entry_hits++;if(4n*c<q-1n)throw Error('entry');}
 }
}
console.log(JSON.stringify(o));
