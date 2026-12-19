// Independent modular Moebius products, with trial mu and multiplication loops.
const assert=require('node:assert/strict');
function mu(n){let sign=1; for(let p=2;p*p<=n;p++){if(n%p===0){n/=p;sign=-sign;if(n%p===0)return 0;}}return n>1?-sign:sign;}
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function power(b,e,m){let x=1;while(e){if(e%2===1)x=x*b%m;b=b*b%m;e=Math.floor(e/2);}return x;}
function inv(a,m){for(let i=1;i<m;i++)if(a*i%m===1)return i;throw Error('no inverse');}
function packet(d,m){let x=1;for(let c=1;c<=d;c+=2)if(d%c===0){let u=mu(d/c),v=(power(2,c,m)+1)%m;if(u===1)x=x*v%m;if(u===-1)x=x*inv(v,m)%m;}return x;}
for(let d=1;d<=2001;d+=2){if(d===1)continue;let s=0;for(let c=1;c<=d;c+=2)if(d%c===0&&c%4===3)s+=mu(d/c);assert.equal(packet(d,5),power(3,(s%4+4)%4,5));assert.equal(packet(d,8),mu(d)===0?1:3);}
function residues(m){return Array.from({length:m},(_,i)=>i).filter(i=>gcd(i,m)===1);}
function check(q,r,f,m){let x=power(2,f,m),A=(x+1)*(power(x,q*r,m)+1)%m,B=(power(x,q,m)+1)*(power(x,r,m)+1)%m; // divisibility of numerator for Q+1 directly, no modular division
assert.equal(gcd(B,m),1);return (A+B)%m;}
let c=[0,0,0];for(let q of residues(20).filter(q=>q%4===3))for(let r of residues(20).filter(q=>q%4===3))for(let f of residues(20)){let y=check(q,r,f,25);assert.equal(y%5,0);let yes=y===0;assert.equal(yes,(q===11&&r===19)||(q===19&&r===11));c[yes?1:0]++;}assert.deepEqual(c,[112,16,0]);
let d=[0,0,0];for(let q of residues(100).filter(q=>q%4===3))for(let r of residues(100).filter(q=>q%4===3)){let y=check(q,r,1,125);assert.equal(y%5,0);d[y===0?2:y%25===0?1:0]++;}assert.deepEqual(d,[350,40,10]);
function prime(p){for(let i=2;i*i<=p;i++)if(p%i===0)return false;return p>=2;}
function val(n,p){let v=0,pp=BigInt(p);while(n%pp===0n){n/=pp;v++;}return v;}
let count=0,ramified=0;
for(let p=3;p<200;p+=2)if(prime(p)){
 let ord=1;while(power(2,ord,p)!==1)ord++;
 let half=ord%4===2?ord/2:0;
 let vs=new Map();for(let i=1;i<=2001;i+=2)vs.set(i,val((1n<<BigInt(i))+1n,p));
 for(let i=1;i<=2001;i+=2){let got=0;for(let j=1;j<=i;j+=2)if(i%j===0)got+=mu(i/j)*vs.get(j);let want=0;
 if(half&&i%half===0){let k=i/half;if(k===1)want=vs.get(half);else{while(k%p===0)k/=p;if(k===1){want=1;ramified++;}}}
 assert.equal(got,want);count++;}
}
console.log('1000 modular packet comparisons; mod25: 128',c.slice(0,2),'; mod125: 400',d,'; valuation:',count,'ramified:',ramified);
