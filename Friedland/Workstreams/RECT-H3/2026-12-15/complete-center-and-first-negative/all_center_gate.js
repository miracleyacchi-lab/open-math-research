/* Exact integer gate and part search, not a rank experiment. */
function shape(A,j){const a=A+1,b=a+j,L=2*A+j,E=2*L-A,r=a*b-E,g=A-4;return {a,b,L,E,r,g};}
function pair(l,u,b,g){if(l.n+u.n+1>b)return false;for(let k=1;k<=Math.min(g,u.h);k++)if((g-k)*(u.h-k)+k*l.v<=l.s-u.s-2)return false;return true;}
function mono(A,j,p){
 const {a,b,L,E,r,g}=shape(A,j);
 if(p>1&&(r-1)*(A-1)<p*(p-1)*(E+1))return false;
 const lo=[],up=[];
 for(const e of p===1?[1]:[p,p+1]){
   const v=Math.floor(L*e/A),s=L*e-A*v,n=2*v-e,h=v-e;
   if(v<=e||n+1>b||2*e>A)return false;
   if(s){
     if(n+3>b||g*(h+1)<A-s)return false;
     lo.push({e,v,s,n,h});
     up.push({e,v:v+1,s:s-A,n:n+2,h:h+1});
   }
 }
 return lo.every(l=>up.every(u=>2*(l.e+u.e)<=A&&pair(l,u,b,g)));
}
function findcert(A,j,c){
 const {a,b,L,E,r,g}=shape(A,j),T=2*c-r,types=[];
 const min=Math.ceil(L*T/A);
 for(let e=1;e<=T;e++){
  const x=Math.floor(L*e/A);
  for(const v of L*e%A?[x,x+1]:[x]){
   const n=2*v-e,h=v-e,s=L*e-A*v;
   if(v<=e||n+1>b||(s<0&&g*h<-s))continue;
   types.push({e,v,n,h,s});
  }
 }
 const mark=types.map((_,i)=>1n<<BigInt(i));
 const cut=(1n<<BigInt(c+1))-1n,low=(1n<<BigInt(min))-1n,visited=new Set;
 function go(s){
   if(visited.has(s))return null;
   visited.add(s);
   const I=types.map((_,i)=>i).filter(i=>(s&mark[i])!==0n);
   const D=Array(T+1).fill(0n);D[0]=1n;
   for(let j=1;j<=T;j++){let x=0n;for(const i of I)if(types[i].e<=j)x|=D[j-types[i].e]<<BigInt(types[i].v);D[j]=x&cut;}
   if((D[T]&~low)===0n)return null;
   let t=T,v=min;while((D[T]&(1n<<BigInt(v)))===0n)v++;
   const sel=[], V=v;
   while(t){const i=I.find(i=>{const z=types[i];return z.e<=t&&z.v<=v&&(D[t-z.e]&(1n<<BigInt(v-z.v)))!==0n;});
     if(i===undefined)throw Error('bad backtrack');sel.push(i);t-=types[i].e;v-=types[i].v;}
   for(const i of sel)if(types[i].s>0)for(const j of sel)if(types[j].s<0&&!pair(types[i],types[j],b,g))
     return go(s^mark[i])||go(s^mark[j]);
   return {a,b,c,parts:sel.map(i=>[types[i].e,types[i].v]),plain:c-V};
 }
 return go((1n<<BigInt(types.length))-1n);
}
const classes=[],certificates=[],remaining=[];
for(let A=5;A<=42;A++){
 for(let j=0;j<A;j++){
  let period=null;
  for(let t=0;t<=16&&!period;t++)for(let p=1;p<=A;p++)if(mono(A,j+t*A,p)){period={A,j,p,begin:j+t*A};break;}
  if(!period)throw Error('no eventual gate for '+[A,j]);
  classes.push(period);
  for(let h=j;h<period.begin;h+=A){
    const {a,b,L,E,r}=shape(A,h);
    const cmin=Math.max(b+1,Math.floor((r-1)*L/(E+1))+1),cmax=Math.min((a-1)*(b-1)-1,Math.floor(r*L/E));
    for(let c=cmin;c<=cmax;c++){const z=findcert(A,h,c);if(z)certificates.push(z);else remaining.push([a,b,c]);}
  }
 }
}
console.log(JSON.stringify({classes:classes.length,eventual:classes.filter(q=>q.begin!==q.j),certified:certificates.length,remaining,certificates},null,2));
