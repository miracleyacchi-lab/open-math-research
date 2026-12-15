function seedScan(lo,hi,deltaMax){let failures=[],total=0,vac=0,started=0,steps=0,maxWidth=0,lastFail=0,endpointPass=0,minGap=Infinity,witnessDigest=2166136261;
for(let a=lo;a<=hi;a++)for(let delta=1;delta<=Math.min(a-3,deltaMax);delta++){const s=a-2-delta,D=a+s-2,P=a*D*delta;
for(let p=0;p<2;p++){const b0=a+p,bM=3*a-((3*a-b0)&1),Smax=2*bM+D;let jr=((-a*(2*b0+s-a+2)%4)+4)%4;jr=jr||4;
let jm=Math.floor((P-1)/Smax);while((jm-jr)%4!==0)jm--;
if((jm>0&&(!(jm*Smax<P)||!((jm+4)*Smax>=P)))|| (jm<=0&&((jm+4)*Smax<P)))throw new Error("top residue");
total++;if(jm<=0){vac++;continue;}
started++;let found=false;
for(let b=b0;b<=bM;b+=2){steps++;const c=b+s,S=2*b+D,N=a*b*c;let R=Math.floor((N+S-1)/S);
while(R*S<N)R++;while((R-1)*S>=N)R--;
const top=(a*(b+c-a+2)+jm)/4,q=R-top,sig=R*S-N;
if(sig<=q){maxWidth=Math.max(maxWidth,b);if(b===b0)endpointPass++;found=true;minGap=Math.min(minGap,q-sig);
 for(const z of [a,delta,p,jm,b,q,sig])witnessDigest=Math.imul(witnessDigest^z,16777619);
 break;}}
if(!found){lastFail=a;failures.push([a,delta,p,jm]);}
}}return {lo,hi,deltaMax,total,vac,started,steps,maxWidth,lastFail,endpointPass,nFail:failures.length,minGap,witnessDigest:witnessDigest>>>0,failures};}
const result=seedScan(1018,39999,131);
console.log(JSON.stringify(result,null,2));
if(result.total!==10213284 || result.started!==10213284 || result.steps!==43464223 || result.nFail!==0 || result.witnessDigest!==2730627540)process.exit(1);
