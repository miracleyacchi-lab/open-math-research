// Independent integer arithmetic replay; no numerical rank assumption.
const ceil=(n,d)=>Math.floor((n+d-1)/d),range=(a,b)=>Array.from({length:Math.max(0,b-a)},(_,i)=>a+i);
function params(a,m){let r=ceil(a*m*m,a+2*m-2),q=Math.floor(r/a),k=r%a,h=m-2*q;return {a,m,r,q,k,h,p:a-2*h-2}}
function eligible({a,h,q,k,p}){return h>=2&&p>=0&&q>=1&&k>=0&&k<a&&(k===0||k-1<=(h-1)**2)}
function old(z){if(!eligible(z))return false;let{a,h,q,k,p}=z;if(!k)return q*p>=h*h;let u=a-k,y=h*h-k,x=y-2*(h-1),C=2*(p+2),D=2*(p+4);
if(k<=u&&a-2>=C){let t=ceil(x,C);if(t<=q&&y<=p*q-p*ceil(t*k,u)+(C-p)*Math.floor((q-t)*k/u))return true}
let b=Math.min(k,u-a%2),d=(k-b)/2,s=u-b;if((b&&a-2<C)||(d&&a-2<D))return false;
let M=k*ceil(Math.max(0,x-D*Math.floor(q*d/k)),C);return M<=q*b&&y<=p*Math.floor(q*s/u)+C*Math.floor((q*b-M)/u)}
function fixed(z){if(!eligible(z)||!z.k)return false;let{a,h,q,k,p}=z,u=a-k,y=h*h-k,x=y-2*(h-1),b=Math.min(k,u-a%2),d=(k-b)/2,s=u-b,C=2*(p+2),D=2*(p+4);
return (!b||(a-2>=C&&q*C>=x+y))&&(!d||(a-2>=D&&q*D>=2*x))&&(!s||q*p>=y)}
function split(z){if(!eligible(z)||!z.k)return false;let{a,h,q,k,p}=z,u=a-k,y=h*h-k,x=y-2*(h-1),C=2*(p+2);if(k>u||a-2<C)return false;
let t=Math.floor(x/C),R=x%C,H=q-t-Number(R>0);if(H<0)return false;
let A=Math.floor(t*k/u),aa=t*k%u,B=Math.floor(H*k/u),bb=H*k%u,G=C-R-p,need=R?k:0;
for(let v=Math.max(0,aa+bb-u);v<=Math.min(aa,bb);v++){let lo=0,hi=0,ok=true;
for(let [i,j,n] of [[0,0,u-aa-bb+v],[1,0,aa-v],[0,1,bb-v],[1,1,v]]){if(!n)continue;let b=p*q-p*(A+i)+(C-p)*(B+j),f0=b>=y,f1=R>0&&b+G>=y;if(!f0&&!f1){ok=false;break}if(!f0)lo+=n;if(f1)hi+=n}
if(ok&&lo<=need&&need<=hi)return true}return false}
let total=0,prior=0,next=0,additional=0,perfect=0;
for(let a=8;a<=101;a++)for(let m=a;m<=Math.floor(a*a/2);m++){let z=params(a,m),o=old(z),n=split(z)||fixed(z);total++;prior+=Number(o);next+=Number(n);if(n&&!o){additional++;if(z.r*(a+2*m-2)===a*m*m)perfect++}}
let families=0;for(let a0 of [93,135])for(let i=0;i<1000;i++){let a=a0+252*i,m=(3*(a-2)**2/7-a+2)/2;
// use BigInt for large exact rank rather than floating-point critical products
let A=BigInt(a),M=BigInt(m),den=A+2n*M-2n,rr=A*M*M/den;if(rr*den!==A*M*M)throw Error("perfect");
let q=(m-(a-3)/2)/2,k=a/3,h=(a-3)/2,x=h*h-k-2*(h-1),t=Math.floor(x/6),R=x%6,H=q-t-1;
if(H<0||H%2||R!==(a0===93?4:5)||t%2!==(a0===93?1:0)||!split({a,m,r:Number(rr),q,k,h,p:1}))throw Error("family");
families++}
const out={total,prior,next,additional,perfect,union:prior+additional,families};
if(total!==169153||prior!==83706||next!==72019||additional!==6449||perfect!==58)throw Error(JSON.stringify(out));
console.log(JSON.stringify(out));
