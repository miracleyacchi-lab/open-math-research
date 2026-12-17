const cases=[[14,70,81],[14,55,61],[14,52,57],[16,85,95],[16,78,86],[18,105,115],[20,145,159],[22,186,203],[22,171,185],[24,221,239],[26,283,306],[38,640,675],[50,1141,1188]];
const out=[];
for(const [a,b,c] of cases){
 const L=a+b-2,r=Math.ceil(a*b*c/(L+c)),E=a*b-r,s=Math.floor(E/L),Y=E-s*L,W=s*(s-1),kappa=W+1,k=Math.ceil(c/kappa),d=c%kappa,ord=d?kappa-d:0,p=ord-ord%2,B=(c-k+ord%2)/2,T=W-2,chain=p?Math.ceil(Math.max(0,T-p)/2):0,F=(k+4)*s+4,N=r-F,f=i=>i*(L-i+1);
 const ok= a>=4&&a<=b&&b<c&&c<L&&c<(a-1)*(b-1)&&Y===1&&r-s*c===1&&L>2*kappa&&[2,3].includes(k)&&f(s+1)>E&&c>27&&B>4&&Number.isInteger(B)&&chain<=B&&chain<=c-k&&F<=b&&a-s-1>=s&&N>L+8*a+b&&N>=4*a-6&&f(2*s)-E>L+6;
 if(!ok)throw Error(JSON.stringify({a,b,c,L,r,s,E,k,N}));
 out.push([a,b,c,s,W,k,p,B,chain,N]);
}
console.log(JSON.stringify(out));
console.log("Literal m=1 arithmetic gates verified:",out.length);
