import assert from 'node:assert/strict';
const pow2=n=>1n<<BigInt(n);
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
const val2=n=>{let k=0;while(n%2===0){n/=2;k++}return k};
const src=n=>pow2(n)+1n;
const R=(b,t)=>src(b*t)/src(b);
const count={gcd:0,signed:0,word:0,blocks:0,composite:0,three:0};
for(let a=1;a<=100;a++)for(let z=a+1;z<=2*a;z++){
 const g=Number(gcd(BigInt(a),BigInt(z)));
 assert.equal(gcd(src(a),src(z)),val2(a)===val2(z)?src(g):1n);count.gcd++;
}
const S=(u,sgn)=>pow2(u)+BigInt(sgn)*pow2((u+1)/2)+1n;
for(let u=1;u<=21;u+=2)for(let q=5;q<=31;q+=2){
 const A=S(u,1),B=S(u,-1),C=S(u*q,1),D=S(u*q,-1);
 assert.equal(A*B,src(2*u));assert.equal(C*D,src(2*u*q));
 const options=[[C,D],[D,C]].filter(([c,d])=>c%A===0n&&d%B===0n&&c>A&&d>B);
 assert(options.length>0);count.signed++;
}
for(const b of [1,2,4,8,16,32])for(let s=5;s<=35;s+=2)for(let q=s+2;q<=s+30;q+=2){
 const d=b*(q-s),beta=pow2(d)*R(b,s)-R(b,q);
 const bits=beta.toString(2),pos=[];
 for(let i=0;i<bits.length;i++)if(bits[i]==='1')pos.push(bits.length-1-i);
 const h=pos.map((p,i)=>(i===0?d:pos[i-1])-p);
 const expected=Array.from({length:b*(q-s)/2},(_,i)=>i%b===0?b+1:1);
 assert.deepEqual(h,expected);count.word++;
 let v=R(b,s);for(let i=0;i<h.length;i++){
 v=pow2(h[i])*v-1n;
 if((i+1)%b===0){assert.equal(v,R(b,s+2*(i+1)/b));count.blocks++;}
 }assert.equal(v,R(b,q));
}
for(const b of [1,4,8,16])for(let t=9;t<=99;t+=2){
 let r=3;while(r*r<=t&&t%r!==0)r+=2;
 if(r*r<=t){assert(R(b,r)>1n&&R(b,r)<R(b,t));assert.equal(R(b,t)%R(b,r),0n);count.composite++;}
}
for(let s=5;s<=10005;s+=2){assert([s,s+2,s+4].some(t=>t%3===0&&t>3));count.three++;}
console.log(JSON.stringify(count));
