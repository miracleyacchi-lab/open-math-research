// Independent reverse-state construction and BigInt arithmetic.
function v(a,p){let k=0;while(a%p===0){a/=p;k++}return k}
function prime(a){if(a<2)return false;for(let d=2;d*d<=a;d++)if(a%d===0)return false;return true}
let state=0,cross=0,affine=0,identity=0,count=0;
for(let V=1;V<=40;V++){
 for(let mask=0;mask<16;mask++){
  let S=[2,3,5,7].filter((_,j)=>mask>>j&1),D=1;for(let q of S)D*=q**v(V,q);
  let w=V/D;
  for(let y=1;y<=w;y++){
   if(S.some(q=>y%q===0))continue;
   let rem=y+w,m=1;for(let q of S)while(rem%q===0){rem/=q;m*=q}
   let candidates=0;
   for(let x=1;x<=w;x++)if(!S.some(q=>x%q===0)&&(y+w)%x===0){
     let t=(y+w)/x;if(t<2||t%2||t>2*V)continue;
     let z=t;for(let q of S)while(z%q===0)z/=q;
     if(z===1){if(x!==rem||t!==m)throw Error('reverse');candidates++}
   }
   if(candidates>1)throw Error('indegree');state++;
  }
 }
 for(let z=1;z<=V;z++)for(let m=2;m<=8*V+2;m+=2)if(m*z>2*V){
  if(BigInt(m*z-2*V)*BigInt(4*V*V)<BigInt(V*m))throw Error('crossing');cross++;
 }
}
for(let p=11;p<=37;p++)if(prime(p))for(let a of [2,4,6])for(let b of [2,4,6])for(let c of [2,4,6]){
 // Compose explicitly instead of computing all affine images.
 let M=a*b*c,K=b*c+c+1,x=0,ret=false;for(let j=0;j<p;j++){x=((M*x-K)%p+p)%p;if(x===0){ret=true;break}}
 if(!ret)throw Error('return');affine++;
}
for(let p=3;p<=41;p+=2)if(prime(p)){
 function visit(q,A,num,den,S,dep){
  if(BigInt(q)!==BigInt(p)*A-S||num*BigInt(q)!==den*BigInt(p+1)*A||BigInt(q)<A*BigInt(p-1))throw Error('path');identity++;
  if(dep)for(let m of [2,4,6,8,10]){let z=m*q-1;if(z<=4000&&prime(z))visit(z,A*BigInt(m),num*BigInt(z+1),den*BigInt(z),S*BigInt(m)+1n,dep-1)}
 }
 visit(p,1n,BigInt(p+1),BigInt(p),0n,5);
}
for(let k=1;k<=30;k++){
 if(2*k*(k+1)+16*(k+3)+2!==2*k*k+18*k+50)throw Error('coefficient');
 for(let D=1;D<=10;D++){let B=1n<<BigInt(k);if(B*(BigInt(D)*B)>=BigInt(D)*B*B+1n)throw Error('macro');count++}
}
console.log('states='+state+' crossings='+cross+' affine='+affine+' prime_path_fragments='+identity+' dyadic_macro='+count+' PASS');
