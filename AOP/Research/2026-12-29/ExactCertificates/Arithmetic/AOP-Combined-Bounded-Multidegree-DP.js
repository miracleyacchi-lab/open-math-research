// Exact diagnostic, conditional on true ceiling. Direct predicate from existing audit.
const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
function direct(a,b,c,r){let p=a-2,L=b+p,d=a*b-L-r,P=p+d;if(d<0)return false;if((p*b)%P===0||Math.floor(b/P)>=Math.max(1,p-1,(2*p+3)*d-2))return true;
 if(a===3){if((d===2&&b>=6)||(d===3&&b>=8)||(d===4&&b>=10))return true;let g=r-c,w=c+1,v=g+2;return g>=0&&(w<=Math.floor(b/P)*v||w>=Math.ceil(b/P)*v)}
 if(d<2||d>b-2)return false;let l=Math.floor((L+d)/d),e=(L+d)%d;if(e===0)return true;if(e!==2||e>Math.min(a-3,b-d-1))return false;let q=Math.floor((d-e)/e),h=(d-e)%e;return l+1+(q+(h>0?1:0))*l<=b;}
function dp(a,b,c,m,s,Delta,bounded){let r=m+1,tail=0;while((tail+1)*(tail+2)/2<=Delta)tail++;let cur=new Int32Array(Delta+1).fill(-1);cur[0]=0;
 for(let j=Math.max(s,r-tail)+1;j<=m;j++){let thr=new Int32Array(Delta+1).fill(-1);for(let e=0;e<=Delta;e++){let u=cur[e];if(u>=0&&e+u+1<=Delta)thr[e+u+1]=Math.max(thr[e+u+1],e)}
 let G=lcm(gcd(j,a),lcm(gcd(j,b),gcd(j,c))),res=null,L=a+b-2;
 if(bounded&&L<c-1){res=new Uint8Array(c);for(let u=0;u<=L;u++)res[j*u%c]=1;}
 let nxt=new Int32Array(Delta+1).fill(-1);nxt[0]=0;let p=-1;for(let e=1;e<=Delta;e++){p=Math.max(p,thr[e]);if(e%G===0&&p>=0&&(!res||res[e%c]))nxt[e]=e-p}cur=nxt;}
 for(let e=1;e<Delta;e++)if(cur[e]>=0&&Delta-e>=cur[e]+1)return false;return true;}
function scan(a){let old=0,extra=0,knownOld=0,knownExtra=0,examples=[],knownExamples=[];for(let b=a;b<=120;b++)for(let c=b+1;c<(a-1)*(b-1);c++){let D=a+b+c-2,N=a*b*c,m=Math.floor(N/D),r=m+1,Delta=r*D-N;if(N%D===0||direct(a,b,c,m))continue;
 let s=c;for(let k=m-1;k>c;k--)if(direct(a,b,c,k)){s=k;break}
 const oldGate=dp(a,b,c,m,s,Delta,false);if(oldGate){old++;if(direct(a,b,c,r))knownOld++;continue}
 if(dp(a,b,c,m,s,Delta,true)){extra++;let z={a,b,c,m,r,s,Delta,G:lcm(gcd(m,a),lcm(gcd(m,b),gcd(m,c)))};if(examples.length<10)examples.push(z);if(direct(a,b,c,r)){knownExtra++;if(knownExamples.length<20)knownExamples.push(z)}}}
 return {old,extra,knownOld,knownExtra,examples,knownExamples};}
const out={3:scan(3),5:scan(5)};console.log(JSON.stringify(out,null,2));