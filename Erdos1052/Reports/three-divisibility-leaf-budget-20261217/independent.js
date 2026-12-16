const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
class Q {constructor(a,b=1){a=BigInt(a);b=BigInt(b);let g=gcd(a,b);this.a=a/g;this.b=b/g;} add(y){return new Q(this.a*y.b+y.a*this.b,this.b*y.b)} sub(y){return this.add(new Q(-y.a,y.b))} mul(y){return new Q(this.a*y.a,this.b*y.b)} div(y){return new Q(this.a*y.b,this.b*y.a)} lt(y){return this.a*y.b<y.a*this.b} val(){return Number(this.a)/Number(this.b)}}
const q=(a,b)=>new Q(a,b), one=q(1), two=q(2), P=q(1024,705), D5=q(7,36), P5=P.mul(q(10,9)).div(one.sub(D5.sub(q(1,10)).sub(q(1,25))));
function D(S){let a=one,b=one;for(let p of S){a=a.mul(q(p,p-1));b=b.mul(q(p,p%3===2?p+1:p-1))}return a.add(b.div(q(3))).sub(q(4,3))}
function mult(S,a){let r=q(2**a+1,2**a);for(let p of S)r=r.mul(q(p*p+1,p*p));return r}
function finite(S){const B=65536, sp=new Uint8Array(B+1);for(let p=2;p*p<=B;p++)if(!sp[p])for(let j=p*p;j<=B;j+=p)sp[j]=1;let u=q(0),r=one,k=0;for(let s=6;s<=B;s+=2){if(s%3!==2)continue;let m=s;for(let p of [2,...S])while(m%p===0)m/=p;if(m!==1)continue;u=u.add(q(2,s));if(!sp[s-1]&&!S.includes(s-1)){r=r.mul(q(s,s-2));k++}}let tail=q(1,3).add(D(S)).sub(u);if(tail.lt(q(0))||!tail.lt(one))throw Error('tail');return [r.div(one.sub(tail)),k,tail]}
function test(c){if(!c)throw Error('failed')}
test(P5.sub(q(204800,119991)).a===0n);test(P5.mul(mult([5],4)).lt(two));
for(let [S,p] of [[[7,11],P.div(q(4,3))],[[11,13],P],[[11,17],P]]){let c=p.div(one.sub(D(S))).mul(mult(S,4));test(c.lt(two));console.log('generic',S,c.val())}
for(let S of [[5,23],[5,31]]){let c=P5.div(one.sub(D(S).sub(D5))).mul(mult(S,4));test(c.lt(two));console.log('generic',S,c.val())}
for(let S of [[5,7],[5,11],[5,13],[5,17],[5,19]]){let a=S.includes(17)?4:6,[c,k,t]=finite(S);c=c.mul(mult(S,a));test(c.lt(two));console.log('finite',S,a,k,t.val(),c.val())}
test(P.div(one.sub(D([11]))).mul(mult([11],4)).lt(two));test(q(5,4).mul(q(26,25)).mul(q(8,7)).mul(q(8,7)).lt(two));
let M=q(2,15),c=P.div(one.sub(q(4,3).mul(M).div(one.sub(M)))).mul(q(17,16)).div(one.sub(M.div(q(5))));test(c.lt(two));console.log('moving support',c.a.toString(),c.b.toString(),c.val());
let C=P5.div(q(4,3));test(C.lt(q(13,10))&&C.lt(q(256,195))&&C.lt(q(50,39)));console.log('3-free without 7',C.a.toString(),C.b.toString(),C.val(),'PASS')
test(q(4,3).mul(q(12,11)).mul(q(44,42)).sub(q(32,21)).a===0n);test(q(4,3).mul(q(24,22)).lt(q(32,21)));test(q(32,21).mul(C).mul(q(65,64)).mul(q(126,125)).lt(two));test(q(5,4).mul(q(4,3)).mul(q(126,125)).mul(q(8,7)).lt(two));console.log('7 forced in single repeated 5, e>=2: PASS');
