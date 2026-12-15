function scanLinear17(lo,hi){let failures=[],total=0,vac=0,steps=0,digest=2166136261,maxSeed=0,maxAFail=0;
for(let a=lo;a<=hi;a++){
const K0=Math.floor(221*a/1250)+1,p0=Math.floor(a/16),C0=(p0+1)*(K0-p0);
const K1=Math.floor(69*a/200)+1,p1=Math.floor(a/10),C1=(p1+1)*(K1-p1);
const K2=Math.floor(3*a/8)+1,p2=Math.floor(27*a/250),C2=(p2+1)*(K2-p2);
for(let delta=1;delta<=a-3;delta++){let s=a-2-delta,D=a+s-2,P=a*D*delta;
for(let par=0;par<2;par++){let b0=a+par,bM=3*a-((3*a-b0)&1),Smax=2*bM+D,bT=17*a+((17*a-b0)&1),ST=2*bT+D;let jr=((-a*(2*b0+s-a+2)%4)+4)%4;jr=jr||4;
let j=Math.min(Math.floor((P-1)/Smax),Math.floor((P-1)/ST)+4,C2,Math.floor(a*delta/2));while((j-jr)%4!==0)j--;
total++;if(j<=0){vac++;continue;}let found=false;
for(let b=b0;b<=bM;b+=2){const c=b+s,x=b+c;let chart=(x>=6*a-1)?C2:(5*x>=24*a+5)?C1:C0;if(j>chart)continue;steps++;const S=2*b+D,N=a*b*c,R=Math.floor((N+S-1)/S),top=(a*(x-a+2)+j)/4,q=R-top,sig=R*S-N;if(sig<=q){found=true;maxSeed=Math.max(maxSeed,b);for(const z of [a,delta,par,j,b,q,sig])digest=Math.imul(digest^z,16777619);break;}}
if(!found){maxAFail=a;failures.push([a,delta,par,j,bT,C0,C1,C2]);}
}}}return {lo,hi,total,vac,steps,failures,maxSeed,maxAFail,digest:digest>>>0};}
const result=scanLinear17(581,1017);
console.log(JSON.stringify(result,null,2));
if(result.total!==695704||result.steps!==782385||result.failures.length||result.digest!==2611445234)process.exit(1);
