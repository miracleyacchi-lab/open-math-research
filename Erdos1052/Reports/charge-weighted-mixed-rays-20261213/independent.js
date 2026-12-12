'use strict';
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
const F=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]};
const add=(x,y)=>F(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
const sub=(x,y)=>F(x[0]*y[1]-y[0]*x[1],x[1]*y[1]);
const mul=(x,y)=>F(x[0]*y[0],x[1]*y[1]);
const sum=a=>a.reduce(add,F(0));const prod=a=>a.reduce(mul,F(1));
const le=(a,b)=>a[0]*b[1]<=b[0]*a[1];const eq=(a,b)=>le(a,b)&&le(b,a);
const ok=x=>{if(!x)throw Error('failed')};
function ray(seed,prefix,tail,H){
  let p=BigInt(seed),M=1n;
  for(const [h,o] of prefix){let m=(1n<<BigInt(h))*BigInt(o);p=p*m-1n;M*=m}
  const m=(1n<<BigInt(tail[0]))*BigInt(tail[1]);
  // Affine recurrence, rather than summing reciprocal prefix terms.
  const Z=F(p*(m-1n)-1n,M*(m-1n));
  let steps=[],height=0,odd=1n,j=0;
  while(height<=H){const [h,o]=prefix[j]??tail;steps.push([height,height+h,odd,odd*BigInt(o)]);height+=h;odd*=BigInt(o);j++}
  const c=[F(seed-1)],O=[1n];
  for(let k=1;k<=H;k++){
    const [l,u,v,w]=steps.find(s=>s[0]<k&&k<=s[1]);
    c.push(k===u?F(2n*(w-v),v*w):F(1n,v));O.push(k===u?w:v);
  }
  // At every complete step, independent finite telescoping check.
  let v=BigInt(seed),den=1n;
  for(const [l,u,o,w] of steps){if(u>H)break;const mm=(1n<<BigInt(u-l))*(w/o);v=mm*v-1n;den*=mm;
    const pref=sum(c.slice(0,u+1).map((x,k)=>mul(x,F(1n,1n<<BigInt(k)))));
    ok(eq(F(v,den),add(pref,F(1n,den))));}
  return {Z,c,O};
}
function replay(){let profiles=0,cuts=0,shells=0,coefficients=0;const H=24;
  const variants=[[1,1],[2,1],[1,5],[3,3],[4,25]];
  for(let r=1;r<=3;r++)for(let v=0;v<100;v++){
    let rays=[];let nonunit=false;
    for(let i=0;i<r;i++){
      let tail=variants[(v+2*i)%variants.length];if(tail[0]!==1||tail[1]!==1)nonunit=true;
      const prefix=[variants[(3*v+i+1)%5],variants[(v+3*i+2)%5],variants[(v+i+3)%5]];
      rays.push(ray(3+((v+5*i)%29),prefix,tail,H));
    }
    if(!nonunit)continue;
    const Z=prod(rays.map(x=>x.Z)),Q=Z[1];
    // Enumerate compositions directly, not iterative convolution.
    const C=[];for(let n=0;n<=H;n++){
      function rec(i,left){if(i===r-1)return rays[i].c[left];let ans=F(0);for(let k=0;k<=left;k++)ans=add(ans,mul(rays[i].c[k],rec(i+1,left-k)));return ans}
      C.push(rec(0,n));
    }
    const T=[],D=[];
    for(let m=0;m<=H;m++){
      const o=rays.reduce((a,x)=>a*x.O[m],1n);D.push(o);
      for(const x of rays){ok(x.O[m]%x.c[m][1]===0n);coefficients++}
      ok(o%C[m][1]===0n);
      const t=sub(mul(Z,F(1n<<BigInt(m))),sum(C.slice(0,m+1).map((x,k)=>mul(x,F(1n<<BigInt(m-k))))));
      ok(t[0]>0n && (Q*o)%t[1]===0n && le(F(1n,Q*o),t));T.push(t);cuts++;
    }
    for(const [a,b] of [[0,12],[4,14],[7,18]]){
      const lhs=sum(D.slice(a,b+1).map(o=>F(1n,Q*o))),mass=sum(C.slice(a+1));
      ok(le(lhs,add(mass,mul(T[H],F(1n,1n<<BigInt(H-b-1))))));
      const k=Math.floor(a/r);let bound=F(0);
      for(let i=0;i<r;i++)bound=add(bound,mul(sum(rays[i].c.slice(k+1)),prod(rays.filter((_,j)=>j!==i).map(x=>sum(x.c)))));
      ok(le(mass,bound));shells++;
    }
    profiles++;
  }
  return {profiles,cuts,shells,coefficients};
}
console.log(JSON.stringify(replay()));
