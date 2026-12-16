// Independent cyclotomic factors by recursive exact division; coefficient checks by integer cross multiplication.
const ds=n=>Array.from({length:n},(_,i)=>i+1).filter(x=>n%x===0);
function packet(q,g,k){const a=new Map();for(const j of ds(k)){let v=BigInt(q)**BigInt(g*j)+1n;for(const t of ds(j))if(t<j){const z=a.get(t);if(v%z!==0n)throw Error('nonexact');v/=z;}a.set(j,v);}return a.get(k);}
const ok=b=>{if(!b)throw Error('check failed')};let pairs=0,coeff=0,constants=0;
for(const q of [3,5,7,11])for(const g of [1,2,4])for(const k of [1,3,5,9,15,25])for(const r of [3,5,7])if(k%r){ok(packet(q,g,k)*packet(q,g,k*r)===packet(q,g*r,k));pairs++;}
function grid(us){let rows=[[]];for(const u of us)rows=rows.flatMap(a=>Array.from({length:u+1},(_,i)=>[...a,i]));return rows;}
for(let s=1;s<=4;s++)for(const u0 of grid(Array(s).fill(3))){const us=u0.map(v=>v+1),N=us.reduce((a,b)=>a*(b+1),1);for(let i=0;i<s;i++){let u=us[i];const levels=us.map((v,j)=>j===i?Array.from({length:v},(_,x)=>x===0?1:x):Array.from({length:v+1},(_,x)=>Math.max(x-1,0)));let totals=Array(s).fill(0),cnt=0;function visit(j,a){if(j===s){cnt++;a.forEach((v,k)=>totals[k]+=v);return;}for(const v of levels[j])visit(j+1,[...a,v]);}visit(0,[]);ok(cnt*(u+1)===N*u);for(let j=0;j<s;j++){let v=us[j];if(j===i)ok(totals[j]*2*u===cnt*(2+u*(u-1)));else ok(totals[j]*2*(v+1)===cnt*v*(v-1));}ok(2+u*(u-1)>=u+1);if(u>=2)ok(3*(u-1)>=u+1);coeff++;}}
for(let h=1;h<=10;h++)for(const C of [2**h,2**h+1,2**(h+1)-1]){const E=BigInt(2*C),B=(8n*BigInt(h+1)*E)**BigInt(2**h-1);ok(32n*E*B<2n**BigInt(2**h*(2*h+12)));ok(BigInt(2**h*(2*h+12))<=2n**BigInt(5*h));constants++;}
console.log(`PASS pairs=${pairs} coefficient_axes=${coeff} constants=${constants}`);
