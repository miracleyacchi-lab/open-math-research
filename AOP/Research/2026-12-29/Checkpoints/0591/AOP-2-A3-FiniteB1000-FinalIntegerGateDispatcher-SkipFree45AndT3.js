// Exact bounded integer arithmetic only; no δ4/5 or t3 prior skip.
const result=(function(){
function F(n,d){return Math.floor(n/d)} function E(n,d){return F(n+d-1,d)}
function kb(a,b,c,d){return Math.min(F(a,b),F(c,d))-1}
function gate(B,C,r){
 if(C-B<=3)return "prior-delta123";
 let h=r-C,m=3*C-2*r,v=2*B-r,w=2*r-3*B,Delta=3*B*C-r*(B+C+1)
 // Direct actual normal grouping, no prior t=3 skip.
 if(v>=1&&B>=v&&h>=0){
  let d=v-1,Q=B+v,N=B-v;
  if(d===0&&Delta<=0)return "direct";
  if(d>=1&&h>=1&&r>=2*h){
   let t=Delta>=0?E(Q,d):F(Q,d),pack=Delta>=0?h*t<=r:r<=h*t;
   if(pack&&(d===1?N>=3&&t<=r:(t<=N&&t*d>N&&t-F(N,d)>=1&&F(N,d)*d>=t-F(N,d)&&N-(t-F(N,d))>d)))return "direct";
  }
 }
 if(h<=0||m<=0||v<=0||w<=0)return "";
 let d,D,g=0,gap=false,dc=E(r,m),df=F(r,m)
 if(Delta>=0&&m*(v-dc)>=h*w){d=D=dc}
 else if(Delta<=0&&m*(v-df)<=h*w){d=D=df}
 else {d=df;D=d+1;g=r-m*d;gap=true;if(!(g>0&&g<m&&m*d<m*v-h*w&&m*v-h*w<m*D))return ""}
 let R=v-D,RR=R+(gap?1:0);if(R<=0)return "";
 // Unified all-cubic extension; exact min-base count, no degree-cost inflation.
 let kT=kb(h,m,R,w),JT=kT+3;
 let dim=R>=2*w?3*R+2*w-JT*w:4*R-3*w;
 if(h>m&&d>=3&&R>=w&&kT>=0&&(kT===0||R>=2*w)&&3*D<=r-g&&dim>=(gap?g+1:1))return "cubic-expanded";
 // Transposed base + four poles.
 let hT=h-m,vT=R-w,rR4=r-7*D,deg4=rR4<=4*R?rR4-3*R:5*R-rR4;
 if(hT>0&&vT>0&&2*hT>=m&&hT<=2*m&&2*vT>=w&&vT+(gap?1:0)<=2*w&&w<=R&&w>=4*D&&rR4>=3*R&&rR4<=5*R&&deg4>=7&&7*D<=r-g)return "seam4";
 // Three-pole long reserve with 4/5 linked or 5/6 short or independent.
 let rR3=r-6*D,H=5*R-rR3;
 if(2*m>=h&&m<=2*h&&2*w>=RR&&w<=2*R&&w>=3*D&&rR3>=4*R&&rR3<=7*R&&6*D<=r-g&&(rR3>=5*R||w<=R||H<=3*R-2*w))return "middle3";
 // Physical nontransposed base, raw independent or J4 one short.
 let k=kb(m,h,w,R),J=k+3,k2=kb(m,h,w,RR);
 if(k>=0&&k2>=0&&J*v<=2*w&&(!gap||r-g>=(J+3)*d))return "rawhigh";
 if(k>=0&&k2>=0&&J===4&&r>6*v&&r<7*v&&7*v-r<=R&&r-6*v>D&&w<=3*R&&w>=4*D&&7*D<=r-g)return "oneshort4";
 return "";
}
const count={},miss=[],byB={};let total=0;
for(let B=3;B<1000;B++)for(let C=B+1;C<=2*B-3;C++){
 let n=3*B*C,t=B+C+1,a=F(n,t),b=E(n,t);
 for(let r=a;r<=b;r++){total++;let g=gate(B,C,r);count[g||"finite"]=(count[g||"finite"]||0)+1;if(!g){miss.push([B,C,r]);byB[B]=(byB[B]||0)+1}}
}
return {total,count,miss,formats:new Set(miss.map(x=>x.slice(0,2).join(","))).size,maxB:Math.max(...miss.map(x=>x[0])),byB}
})();console.log(JSON.stringify(result));