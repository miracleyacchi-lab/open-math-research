function replay(){
  const prime=n=>{if(n<2)return false;for(let j=2;j*j<=n;j++)if(n%j===0)return false;return true};
  const inv=(a,p)=>{for(let i=1;i<p;i++)if(i*a%p===1)return i;throw Error("not unit")};
  function* words(a,d){if(!d){yield [];return}for(const x of a)for(const w of words(a,d-1))yield [x,...w]}
  function ck(x){if(!x)throw Error("check")}
  let affine=0,ratio=0,periodic=0,nested=0;
  for(let p=3;p<=79;p++){if(!prime(p)||p===5)continue;for(let d=1;d<=3;d++){
   for(const w of words([2,4,10,20],d)){let M=1,C=0;for(const m of w){M=M*m%p;C=(m*C+1)%p}let z=0;for(let j=1;j<=p;j++){z=(M*z-C+p)%p;if(z===0)break}ck(z===0);affine++}
   for(const w of words([[2,1],[5,2],[4,5],[25,4]],d)){let r=1;for(const [a,b] of w)r=r*a*inv(b%p,p)%p;let z=1;for(let j=1;j<p;j++){z=z*r%p;if(z===1)break}ck(z===1);ratio++}
  }}
  for(let d=1;d<=6;d++)for(const w of words([0,1,2],d)){const v=Array.from({length:d*20},(_,j)=>w[j%d]);for(let k=d;k<=2*d;k++){ck(new Set(Array.from({length:v.length-k+1},(_,i)=>v.slice(i,i+k).join(","))).size<=d);periodic++}}
  for(const p of [3,7,11])for(const mode of ["affine","ratio"])for(let seed=1;seed<=12;seed++){
   const d=mode==="affine"?p:p-1, x=mode==="affine"?0:1;
   let w=[],S=[0];for(let j=1;j<=d;j++){const old=w;w=[...old,1+(seed*j%(p-1)),...old];S.push(w.length)}
   let v=x;const F=[x];for(const m of w){v=mode==="affine"?(m*v-1+p)%p:m*v%p;F.push(v)}
   let hit=false;for(let i=0;i<=d;i++)for(let j=i+1;j<=d;j++)if(F[S[i]]===F[S[j]]){ck(F[S[j]-S[i]]===x);hit=true;nested++}
   ck(hit);
  }
  return {affine,ratio,periodic,nested};
}
console.log(JSON.stringify(replay()));
