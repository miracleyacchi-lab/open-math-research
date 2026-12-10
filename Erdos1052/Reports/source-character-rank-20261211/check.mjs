function check(){
 const assert=(x)=>{if(!x)throw Error("assertion failed")};
 const ms=[2n,4n,8n,10n,20n,50n];let wordChecks=0,branchChecks=0,rankChecks=0,coordinateChecks=0,actualRoots=0;
 function pow(x,n){return x**BigInt(n)}
 function apply(w,x){for(const m of w)x=m*x-1n;return x}
 function repeatPair(w,t,p,d){
  let A=1n,B=0n;
  for(const m of w){A=m*A;B=m*B+1n}
  assert(B>0n&&B<A);
  let T=pow(A,t);
  return [T*((A-1n)*p-B*d)+B*d,(A-1n)*d];
 }
 for(const m of ms)for(const n of ms)for(const l of ms)for(const w of [[m],[m,n],[m,n,l]])for(let t=1;t<=6;t++)for(const y of [3n,7n,19n,79n]){
   let direct=y;for(let j=0;j<t;j++)direct=apply(w,direct);
   const [p,d]=repeatPair(w,t,y,1n);assert(p===d*direct);wordChecks++;
 }
 for(const m of ms)for(const n of ms)for(let k=1;k<=5;k++)for(let l=1;l<=5;l++){
   let y=3n,z=7n;for(let i=0;i<k;i++)y=apply([m,n],y);for(let i=0;i<l;i++)z=apply([n,m],z);
   const [p,d]=repeatPair([m,n],k,3n,1n),[q,f]=repeatPair([n,m],l,7n,1n);
   const [r,s]=repeatPair([m,n,m],2,m*p*q-d*f,d*f);
   assert(r===s*apply([m,n,m],apply([m,n,m],m*y*z-1n)));branchChecks++;
 }
 for(let a=-7;a<=7;a++)for(let b=-7;b<=7;b++){
   let uv=null;
   for(let r=-8;r<=8&&!uv;r++)for(let s=-8;s<=8;s++)if(a*r+b*s===1){uv=[r,s];break}
   if(!uv)continue;
   const [r,s]=uv;for(const [x,y] of [[3,-2],[-5,4],[0,1]]){
    const X=a*x+b*y,Y=-s*x+r*y;assert(r*X-b*Y===x&&s*X+a*Y===y);coordinateChecks++;
   }
 }
 for(let a=-4;a<=4;a++)for(let b=-4;b<=4;b++)for(let h=0;h<8;h++)for(let w=0;w<8;w++){
   const H=13n,W=17n,A=BigInt(a),B=BigInt(b),x=BigInt(h),y=BigInt(w);
   assert(A*(H*y-x*W)==(A*H+B*x)*y-(A*W+B*y)*x);rankChecks++;
 }
 for(const [a,e,ps] of [[2,1,[3]],[6,1,[3,7,13]],[18,4,[3,7,11,13,19,37,79,109,157,313]]]){
   const P=ps.map(BigInt);let left=(pow(2n,a)+1n)*(pow(5n,e)+1n),right=pow(2n,a+1)*pow(5n,e);
   for(const p of P){left*=p+1n;right*=p}assert(left===right);
   function calc(p){const ch=P.filter(q=>(p+1n)%q===0n);let v=1n,M=1n;for(const q of ch){const [z,t]=calc(q);v*=z;M*=t}let m=(p+1n)/v;assert(m%2n===0n);return [m*v-1n,m*M]}
   for(const n of [pow(2n,a)+1n,pow(5n,e)+1n])for(const p of P)if(n%p===0n){const [q,M]=calc(p);assert(p===q&&M<2n*q);actualRoots++}
 }
 return {wordChecks,branchChecks,coordinateChecks,rankChecks,actualRoots};
}
console.log(JSON.stringify(check()));
