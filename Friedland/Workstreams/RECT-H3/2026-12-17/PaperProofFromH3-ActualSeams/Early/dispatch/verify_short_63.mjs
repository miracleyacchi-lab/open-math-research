function scanLinear17(lo,hi){let failures=[],total=0,vac=0,steps=0,digest=2166136261,maxSeed=0,maxAFail=0;
for(let a=lo;a<=hi;a++){
const K0=Math.floor(17*a/100)+1,p0=Math.floor(a/16),C0=(p0+1)*(K0-p0);
const K1=Math.floor(69*a/200)+1,p1=Math.floor(a/10),C1=(p1+1)*(K1-p1);
const K2=Math.floor(3*a/8)+1,p2=Math.floor(27*a/250),C2=(p2+1)*(K2-p2);
for(let delta=1;delta<=a-3;delta++){let s=a-2-delta,D=a+s-2,P=a*D*delta;
for(let par=0;par<2;par++){let b0=a+par,bM=17*a-((17*a-b0)&1),Smax=2*bM+D,bT=17*a+((17*a-b0)&1),ST=2*bT+D;let jr=((-a*(2*b0+s-a+2)%4)+4)%4;jr=jr||4;
let j=Math.min(Math.floor((P-1)/Smax),Math.floor((P-1)/ST)+4,C2,Math.floor(a*delta/2));while((j-jr)%4!==0)j--;
total++;if(j<=0){vac++;continue;}let found=false;
for(let b=b0;b<=bM;b+=2){const c=b+s,x=b+c;let chart=(x>=6*a-1)?C2:(5*x>=24*a+5)?C1:C0;if(j>chart)continue;steps++;const S=2*b+D,N=a*b*c,R=Math.floor((N+S-1)/S),top=(a*(x-a+2)+j)/4,q=R-top,sig=R*S-N;if(sig<=q){found=true;maxSeed=Math.max(maxSeed,b);for(const z of [a,delta,par,j,b,q,sig])digest=Math.imul(digest^z,16777619);break;}}
if(!found){maxAFail=a;failures.push([a,delta,par,j,bT,C0,C1,C2]);}
}}}return {lo,hi,total,vac,steps,failures,maxSeed,maxAFail,digest:digest>>>0};}
const r1=scanLinear17(63,84),r2=scanLinear17(85,1017);
console.log(JSON.stringify([r1,r2],null,2));
if(r1.total!==3102||r1.steps!==14238||r1.digest!==2273077824||r1.failures.length!==3||r2.total!==1022568||r2.steps!==1257476||r2.digest!==1940567963||r2.failures.length!==4)process.exit(1);
const exceptional=[[73,1,1,5076,5146,36,0,"positive"],[76,2,8,1315,1387,36,2,"beyond"],[76,2,4,2701,2773,37,0,"positive"],[77,1,1,5662,5736,38,0,"positive"],[101,1,5,1892,1990,49,-1989,"positive"],[101,1,1,9850,9948,50,0,"positive"],[104,1,4,2539,2640,50,3,"beyond"],[122,1,6,2311,2430,59,-2429,"positive"],[122,1,2,7171,7290,60,1,"smallY"],[160,1,8,2993,3150,77,-3149,"positive"],[160,1,4,6143,6300,78,1,"beyond"]];
const groups=new Map();
for(const row of exceptional){const [a,delta,J,b,c,s,Y,method]=row,L=a+b-2,D=a+c-b-2,P=a*D*delta,S=2*b+D,r=Math.ceil(a*b*c/(L+c)),E=a*b-r;
if(!(a+b-c-2===delta && c<(a-1)*(b-1) && c<L && J===4*r-a*(b+c-a+2) && (J-4)*S<P && P<=J*S && P>J*(S-4)))throw Error("plateau arithmetic "+ row);
let sc=1;while(sc+1<a&&(sc+1)*(L-sc)<=E)sc++;
if(sc!==s||Y!==E-s*L)throw Error("canonical");
const jp=(s+1)*L-E,W=s*(s-1),R=L%jp,q=Math.floor(L/jp);
if(!((method==="positive"&&Y<=0)||(method==="beyond"&&Y>0&&s>=30&&jp-R<=(q+1)*W)||(method==="smallY"&&s>=60&&Y>0&&Y<20&&L>2*(W+Y))))throw Error("archived gate "+row);
const par=(b-a)%2,key=[a,delta,par].join(":");if(!groups.has(key))groups.set(key,[]);groups.get(key).push(J);
}
let covered=0;for(const result of [r1,r2])for(const [a,delta,par,j] of result.failures){
const key=[a,delta,par].join(":"),actual=groups.get(key)||[];
for(let k=j;k>0;k-=4){if(!actual.includes(k))throw Error("missing exception "+key+"/"+k);covered++}
}
if(covered!==exceptional.length)throw Error("extra exceptional row");
console.log("All exceptional plateau first-width gates checked:",covered);
