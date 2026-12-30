// Arithmetic ONLY. Direct general-d and cubic extended gate require proof review.

function params(B,C,r){
 let h=r-C,m=3*C-2*r,v=2*B-r,w=2*r-3*B,Delta=3*B*C-r*(B+C+1)
 if(h<=0||m<=0||v<=0||w<=0)return {B,C,r,h,m,v,w,Delta,bad:true}
 let d,D,g=0,gap=false, row=Delta>=0,col=Delta<=0
 let dc=Math.ceil(r/m),df=Math.floor(r/m)
 if(row&&m*(v-dc)>=h*w){d=D=dc}
 else if(col&&m*(v-df)<=h*w){d=D=df}
 else {d=df;D=d+1;g=r-m*d;gap=true;if(!(g>0&&g<m&&m*d<m*v-h*w&&m*v-h*w<m*D))return {bad:true}}
 return {B,C,r,h,m,v,w,Delta,d,D,g,gap,R:v-D}
}
function kbase(a,b,c,d){return Math.floor(Math.min(a/b,c/d))-1}
function directNormal(B,C,r){
 let v=2*B-r,h=r-C,d=v-1,Q=B+v,N=B-v,Delta=3*B*C-r*(B+C+1)
 if(v<1||N<0||h<0)return false
 if(d===0)return Delta<=0
 if(h<=0||r<2*h)return false
 let t=Delta>=0?Math.ceil(Q/d):Math.floor(Q/d)
 if(Delta>=0 ? h*t>r : r>h*t)return false
 if(d===1)return N>=3&&t<=r
 if(t>N||t*d<=N)return false
 let nF=Math.floor(N/d),nL=t-nF
 return nL>=1&&nF*d>=nL&&N-nL>d
}
function gate(B,C,r){
 const delta=C-B,t=2*B-C
 if(delta<=5||t===3)return "prior"
 if(directNormal(B,C,r))return "direct-candidate"
 const p=params(B,C,r);if(p.bad)return ""
 let {h,m,v,w,d,D,g,gap,R,Delta}=p;
 if(R<=0)return ""
 let rr=R+(gap?1:0);
 let kT=kbase(h,m,R,w),JT=kT+3
 if(h>m&&d>=3&&R>=2*w&&kT>=1&&D<=h&&(!gap||3*R+2*w-JT*w>=g+1))return "cubic"
 let hT=h-m,vT=R-w
 let rR4=r-7*D,deg4=(rR4<=4*R)?rR4-3*R:5*R-rR4;
 if(hT>0&&vT>0&&2*hT>=m&&hT<=2*m&&2*vT>=w&&vT+(gap?1:0)<=2*w&&w<=R&&w>=4*D&&rR4>=3*R&&rR4<=5*R&&deg4>=7&&7*D<=r-g)return "seam4"
 let rR3=r-6*D,H=5*R-rR3
 if(2*m>=h&&m<=2*h&&2*w>=rr&&w<=2*R&&w>=3*D&&rR3>=4*R&&rR3<=7*R&&6*D<=r-g&&(rR3>=5*R||w<=R||H<=3*R-2*w))return "middle3"
 let k=kbase(m,h,w,R),J=k+3,k2=kbase(m,h,w,rr)
 if(k>=0&&k2>=0&&J*v<=2*w&&(!gap||r-g>=(J+3)*d))return "rawhigh"
 if(k>=0&&k2>=0&&J===4&&r>6*v&&r<7*v&&7*v-r<=R&&r-6*v>D&&w<=3*R&&w>=4*D&&7*D<=r-g)return "oneshort4"
 return ""
}

function cubicExtended(B,C,r){
 let p=params(B,C,r);if(p.bad)return false;
 let {h,m,d,D,R,w,r:rr,g,gap}=p;if(R<=0)return false;
 let k=Math.floor(Math.min(h/m,R/w))-1,J=k+3;
 let dim=R>=2*w ? 3*R+2*w-J*w : 4*R-3*w;
 return h>m&&d>=3&&R>=w&&k>=0&&3*D<=rr-g&&dim>=(gap?g+1:1)&&(k===0||R>=2*w);
}
let missed=[],count={},tot=0;
for(let B=3;B<1000;B++)for(let C=B+1;C<=2*B-3;C++){
 let den=B+C+1,num=3*B*C,rs=[Math.floor(num/den),Math.ceil(num/den)];if(rs[0]===rs[1])rs.pop();
 for(let r of rs){tot++;let g=gate(B,C,r)|| (cubicExtended(B,C,r)?"cubic-extended":"");count[g||"unassigned"]=(count[g||"unassigned"]||0)+1;if(!g)missed.push([B,C,r])}
}
console.log(JSON.stringify({tot,count,formats:new Set(missed.map(x=>x.slice(0,2).join(","))).size,maxB:Math.max(...missed.map(x=>x[0])),missed}))
