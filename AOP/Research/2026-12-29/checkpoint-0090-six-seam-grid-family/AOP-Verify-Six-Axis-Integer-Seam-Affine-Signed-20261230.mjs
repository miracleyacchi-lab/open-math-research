
const A=[0,1,2,3,4,5], F=(n,d)=>Math.floor(n/d),list=f=>A.map(f);
const add=(x,y)=>[x[0]+y[0],x[1]+y[1]],sub=(x,y)=>[x[0]-y[0],x[1]-y[1]],sc=(x,n)=>x.map(v=>v*n),cn=n=>[n,0],ok=(x,n=0)=>x[0]>=n&&x[1]>=0;
const le=(x,y,n=0)=>ok(sub(y,x),n), min=xs=>xs.slice().sort((a,b)=>a[1]-b[1]||a[0]-b[0])[0],max=xs=>xs.slice().sort((a,b)=>b[1]-a[1]||b[0]-a[0])[0];
const ec=[6,5,4,4,3,2,2,1];
function check(s,u,j,B,C){
 let z=Math.ceil((B-u)/3);while(z%12!==j)z++;
 const b=[3*z+u,36],b0=b[0],e=ec[s];
 const kappa=16-2*s-3*e,sigma0=kappa*b0-e*(s+4),slope=kappa*36;
 const sg=list(g=>[F((g+1)*sigma0,6)-F(g*sigma0,6),slope/6]); // exact as B steps by12.
 const v=list(i=>F((i+1)*(2*u+e),6)-F(i*(2*u+e),6));
 const K=list(i=>[z+v[i],12]), M=list(i=>sub(b,K[i])), d=list(i=>sub(M[i],K[(i+1)%6]));
 const h=list(i=>min([d[i],sub(K[(i+3)%6],cn(1))]));
 const L=list(g=>[2*z+s+v[(g+5)%6]+v[g],24]), N=list(g=>sub([4*b0-e,144],add(M[(g+5)%6],M[g])));
 const times=(x,y)=>[x[0]*y[0],x[0]*y[1]+x[1]*y[0],x[1]*y[1]];
 const I=list(g=>{const i=(g+4)%6,a=times(M[i],d[i]),c=times(K[g],L[g]);if(a[2]!==c[2])throw Error("quadratic");return sub(add(sub(a,c),N[g]),sg[g]);});
 let acc=[0,0];const raw=I.map(x=>acc=add(acc,x));if(acc[0]||acc[1])throw Error("cyclic identity");
 const at=min(raw);
 const Cc=raw.map(x=>sub(x,at));if(Cc.some(x=>!ok(x)))return false;
 const Kplus=max(K), mu=list(i=>sub(M[i],K[(i+3)%6])), mumin=min(mu);
 const fam=(C,shift)=>{
  const Y=Cc.map(x=>add(x,[F(C*z,12)+shift,C]));
  const mail=list(i=>Y[(i+2)%6]);
  const l=list(i=>F(mail[i][0],h[i][0])), p=list(i=>sub(mail[i],sc(h[i],l[i]))), n=list(i=>sub(M[i],cn(l[i]+1)));
  for(let i of A) {
   const g=(i+2)%6,s=(i+3)%6,j=(i+5)%6;
   if(l[i]<0 || !ok(p[i],1)||!le(p[i],h[i],1)||!ok(d[i],1)||!le(d[i],K[g],1)||!le(d[i],K[s])||
     !le(Kplus,n[i])||!le(sub(add(K[s],d[i]),p[i]),n[i])||!le(add(M[i],cn(-l[i]+l[j]+1)),L[g]))return false;
   const bg=[(g+1)%6,(g+2)%6],R=l[i]+l[bg[0]]+1+l[bg[1]]+1;
   const Kminus=sub(K[g],add(p[j],cn(1)));
   const wide=mu.every(m=>le(Kplus,m))&&ok(Kminus,2*l[i]);
   const narrow=le(add(p[j],cn(1+R)),min([K[g],mumin]))&&ok(Kminus,R+l[i]);
   if(!wide&&!narrow)return false;
  }
  return {C,shift,l,p0:p.map(x=>x[0]),pSlope:p.map(x=>x[1]),minB:b0};
 };
 for(let q=1;q<24;q++)for(let u0=0;u0<=75;u0++)for(const p of u0?[u0,-u0]:[0]){const w=fam(q,p);if(w)return w;}
 return false;
}

const b0=120,bad=[],good=[];
for(let s=0;s<=6;s++)for(let u=0;u<3;u++)for(let j=0;j<12;j++){
 const z=check(s,u,j,b0);if(!z)bad.push([s,u,j]);else good.push({s,u,j,...z});
}
if(bad.length||good.length!==252)throw Error("affine seam verifier failure "+JSON.stringify(bad));
console.log(JSON.stringify({b0,rayCount:good.length,good}));
