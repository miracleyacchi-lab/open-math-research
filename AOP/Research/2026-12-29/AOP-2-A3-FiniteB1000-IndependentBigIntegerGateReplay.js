function independentGateInventory(){
const min=(a,b)=>a<b?a:b,ceil=(a,b)=>a/b+(a%b===0n?0n:1n);
const base=(a,b,c,d)=>min(a/b,c/d)-1n;
function classify(B,C,r){
const h=r-C,m=3n*C-2n*r,v=2n*B-r,w=2n*r-3n*B,delta=3n*B*C-r*(B+C+1n);
if(C-B<=3n)return "prior-delta123";
if(v>=1n&&v<=B&&h>=0n){
let dd=v-1n,Q=B+v,N=B-v;
if(dd===0n&&delta<=0n)return "direct";
if(dd>0n&&h>=1n&&r>=2n*h){
let group=delta>=0n?ceil(Q,dd):Q/dd,signed=delta>=0n?h*group<=r:r<=h*group;
if(signed){if(dd===1n&&N>=3n&&group<=r)return "direct";
if(dd>=2n){let saturated=N/dd,remaining=group-saturated;if(group<=N&&group*dd>N&&remaining>=1n&&saturated*dd>=remaining&&N-remaining>dd)return "direct";}}
}}
if(h<=0n||m<=0n||v<=0n||w<=0n)return "finite";
let d,D,g=0n,extra=0n;const hi=ceil(r,m),lo=r/m;
if(delta>=0n&&m*(v-hi)>=h*w)d=D=hi;
else if(delta<=0n&&m*(v-lo)<=h*w)d=D=lo;
else {d=lo;D=lo+1n;g=r-m*d;extra=1n;const u=m*v-h*w;if(!(g>0n&&g<m&&m*d<u&&u<m*D))return "finite";}
const R=v-D,RR=R+extra;if(R<=0n)return "finite";
const kt=base(h,m,R,w),T=R>=2n*w?3n*R+2n*w-(kt+3n)*w:4n*R-3n*w;
if(h>m&&d>=3n&&R>=w&&kt>=0n&&(kt===0n||R>=2n*w)&&3n*D<=r-g&&T>=(extra?g+1n:1n))return "cubic-expanded";
const hh=h-m,vv=R-w,r4=r-7n*D,tail=r4<=4n*R?r4-3n*R:5n*R-r4;
if(hh>0n&&vv>0n&&2n*hh>=m&&hh<=2n*m&&2n*vv>=w&&vv+extra<=2n*w&&w<=R&&w>=4n*D&&3n*R<=r4&&r4<=5n*R&&tail>=7n&&7n*D<=r-g)return "seam4";
const r3=r-6n*D;
if(2n*m>=h&&m<=2n*h&&2n*w>=RR&&w<=2n*R&&w>=3n*D&&4n*R<=r3&&r3<=7n*R&&6n*D<=r-g&&(r3>=5n*R||w<=R||5n*R-r3<=3n*R-2n*w))return "middle3";
const k=base(m,h,w,R),J=k+3n,k2=base(m,h,w,RR);
if(k>=0n&&k2>=0n&&J*v<=2n*w&&(!extra||r-g>=(J+3n)*d))return "rawhigh";
if(k>=0n&&k2>=0n&&J===4n&&r>6n*v&&r<7n*v&&7n*v-r<=R&&r-6n*v>D&&w<=3n*R&&w>=4n*D&&7n*D<=r-g)return "oneshort4";
return "finite";
}
let count={},miss=[],total=0;
for(let B=3n;B<1000n;B++) for(let C=B+1n;C<=2n*B-3n;C++){let top=3n*B*C,bot=B+C+1n,r0=top/bot,r1=ceil(top,bot);for(let r=r0;r<=r1;r++){total++;let k=classify(B,C,r);count[k]=(count[k]||0)+1;if(k==="finite")miss.push([Number(B),Number(C),Number(r)]);}}
return {total,count,miss,formats:new Set(miss.map(x=>x.slice(0,2).join(","))).size,maxB:Math.max(...miss.map(x=>x[0]))}
}