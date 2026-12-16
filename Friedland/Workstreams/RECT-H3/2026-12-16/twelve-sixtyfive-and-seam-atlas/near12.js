function sieve(a,b,c,opts={}) {
 const L=a+b-2,t=c-L,R=Math.ceil(a*b*c/(L+c)),E=a*b-R,sig=R*L-c*E;
 if(E<=2*b) return "upper";
 if(R%a===0) return "div";
 if(R===Math.ceil(a*(2*b+t)/4)&&b>=3*t+8) return "four";
 let m=Math.floor(R/a),h=R-a*m,D=2*m-b
 let all=(f)=>{let out=[];for(let i=0;i<a;i++)out.push(f(i));return out;}
 let M=i=>m+Math.floor((i+1)*h/a)-Math.floor(i*h/a),K=i=>b-M(i),d=i=>M(i)+M(i+1)-b,ell=g=>c-M(g)-M(g-1),N=g=>R-M(g)-M(g-1)
 let kplus=b-m;
 if(D<=0||all(i=>d(i)<=1||K(i+2)<=d(i)||K(i+3)<=d(i)).some(Boolean)) return "zero";
 let rot=opts.rot||0,del=i=>opts.adj?opts.adj[(i+a)%a]:Math.floor((i+1+rot)*sig/a)-Math.floor((i+rot)*sig/a)
 let X=g=>K(g)*ell(g)-N(g)+del(g), C=[0]; for(let i=1;i<a;i++)C.push(C[i-1]+M(i)*d(i)-X(i+2));
 let mid=Math.floor(((D+Math.floor(2*h/a)+.5)*m-Math.max(...C)-Math.min(...C))/2);
 function reg(k,l,p,n,q,m){
   if(k<=0||l<=0)return 0;
   if(k<=Math.min(n,m))return k*Math.min(l,p+q);
   if(p>=l&&q>=l&&p>=Math.ceil(p*n/l)+3&&q>=Math.ceil(q*m/l)+3)return Math.min(k*l,p*n+q*m);
   function single(k,l,p,n){
      if(k<=0||l<=0)return 0;
      if(p<=l||k<=n)return Math.min(k,n)*Math.min(p,l);
      return Math.min(p*n,Math.max(n,Math.min(k,p-3))*l)
   }
   let cuts=(k,l,p,n)=>p<=l?[0,n]:[0,n,Math.max(n,p-3),Math.floor(p*n/l),Math.ceil(p*n/l)];
   let val=0;
   let calc=(u)=>{u=Math.max(0,Math.min(u,k));val=Math.max(val,single(u,l,p,n)+single(k-u,l,q,m))};
   for(let i of cuts(k,l,p,n))calc(i);
   for(let i of cuts(k,l,q,m))calc(k-i);
   if(k<=n)val=Math.max(val,k*Math.min(p,l)+single(k,l-p,q,m));
   if(k<=m)val=Math.max(val,k*Math.min(q,l)+single(k,l-q,p,n));
   return val;
}
 function* shifts(opt){let arr=[], up=opt=="mix"?Math.min(Math.min(...all(i=>M(i)*d(i)-C[i]-1))-mid,opts.steps||30):Math.min(...all(i=>M(i)*d(i)-C[i]-1))+Math.min(...C);let lo=opt=="mix"?Math.max(1-Math.min(...C)-mid,-up):0; if(opt=="mix"){for(let t=0;t<=up;t++) for(let sign of (t==0?[0]:[1,-1])) if(sign*t>=lo)yield mid+sign*t}else{let cm=Math.min(...C);for(let j=0;j<=Math.min(up,opts.steps||30);j++)yield -cm+j} return arr}
 let ys=all(i=>0),Q=all(i=>0),rs=all(i=>0),ps=all(i=>0),fi=i=>(i+a)%a,p=i=>ps[fi(i)],e=i=>+(r(i)>0),q=i=>Q[fi(i)],r=i=>rs[fi(i)]
 let prep=(k)=>{for(let i=0;i<a;i++){ys[i]=C[i]+k;Q[i]=Math.floor(ys[i]/d(i));rs[i]=ys[i]%d(i);ps[i]=M(i)-Q[i]-+(rs[i]>0);if(ys[i]<0||ps[i]<=0)return false}return true};
 function mix(){
 if(!opts.noMix && 3*(D+2)<=m+10 && 100*t<=52*b){
  let base=all(i=> {let ar=all(j=>j==i?0:M(i)+M(j)-b).sort((x,y)=>y-x);return ar[0]+ar[1]+ar[2]<=M(i)&&2*d(i)<=M(i)}).every(Boolean)
  if(base) for(let k of shifts("mix")){if(!prep(k)) continue;
   let ok=true;
   for(let g=0;g<a;g++){
    let i=g-2,j=g-3,P=p(i),Q=q(j),K0=K(g),l=ell(g),ni=d(i)+1,nj=d(j)+1,T=P*ni+Q*nj,rs1=e(i)*(d(i)-r(i)+1),rs2=e(j)*(r(j)+1),h0=T+rs1+rs2;
    if(P<ni||Q<nj||P>K0||Q>K0||p(j)>K0||q(i)>K0||h0>K0*l||reg(K0,l,P,ni,Q,nj)<T){ok=false;break}
    for(let count of [1,2]){
      let rank=reg(K0,l-count,P,ni,Q,nj),req=count==1?Math.max(rs1,rs2):rs1+rs2;
      if(rank+K0*count-T<req){ok=false;break}
    }
    if(!ok)break;
    let blocks=[[q(i),d(i)],[p(j),d(j)]];
    for(let u=g+1;u<g+a-3;u++)blocks.push([p(u),d(u)],[q(u),d(u)]);
    let av=Math.min(...blocks.map(b=>b[0]-b[1]));
    if(reg(K0-av,l,P,ni,Q,nj)<(K0-av)*l){
     let caps=blocks.map(e=>e[0]-e[1]).sort((x,y)=>x-y),loads=blocks.map(e=>e[0]).sort((x,y)=>y-x),cap=0,load=0;
     for(let s=0;s<caps.length;s++) {
        cap+=caps[s];load+=loads[s];
        if(cap>=K0)break;
        if(cap*l+reg(K0-cap,l,P,ni,Q,nj)<Math.min(K0*l,h0+load)){ok=false;break}
     }
    }
    if(!ok)break;
   }
   if(ok){return "mix"}
  }
 }
 }
 function repeat(){
 if(!opts.noRep && 4*t>=b){
  for(let k of shifts("rep")){if(!prep(k))continue;
   let ok=true; for(let i=0;i<a;i++) {
    let g=i+2,j=i-1,n=d(i)+1, p0=p(i),l=ell(g),K0=K(g),q0=q(j),delta=N(g)-p0-q0-e(i)-e(j)-del(g),l2=l-q0-e(j),pn=p0+e(i);
    if(delta<0||l<=0||(e(i)&&(p0<2*d(i)-r(i)||(p0-d(i)+r(i)<K(i+3)&&(p0<2*d(i)||K(i+3)-p0+d(i)-r(i)>d(i+1)+1||p(i+1)<ell(i+3)))))||p0<K0+(pn<=2*l2?3:5)||p0<kplus||(delta<(a-3)*K0&&!(l<=p0&& Math.ceil((K0*l-p0*n)/l)*(a-3)<=delta&&all(u=>p(u)>=2*d(u)+Math.ceil((K0*l-p0*n)/l)).every(Boolean)))||l2<=0){ok=false;break}
    let seam=K0*l2>=pn*n && 2*pn<=5*l2;
    let rep=K0>n && p0-l>=3*q0+1 && 2*pn<=5*l2&&delta>=r(i)+q0*(n-d(j));
    if(!seam&&!rep){ok=false;break}
   }
   if(ok){return "rep"}
  }
 }
 }
 if(100*t>=43*b)return repeat()||mix()||"fail"; return mix()||repeat()||"fail";
}
function targeted(a,b,t){
 let c=a+b-2+t,L=a+b-2,R=Math.ceil(a*b*c/(L+c)),sig=R*L-c*(a*b-R);
 let M=i=>Math.floor((i+1)*R/a)-Math.floor(i*R/a),K=i=>b-M(i),d=i=>M(i)+M(i+1)-b,ell=g=>c-M(g)-M(g-1),N=g=>R-M(g)-M(g-1),Y=Array.from({length:a},(_,g)=>M(g-2)*d(g-2)-K(g)*ell(g)+N(g));
 for(let rot=0;rot<a;rot++){
  let w=sig,adj=Array(a).fill(0);for(let i=rot;i<rot+a;i++){adj[i%a]=Math.min(w,Math.max(0,Y[i%a]));w-=adj[i%a]}
  if(w!==0)throw Error("adjustment");
  for(let z of [adj]){
   let v=sieve(a,b,c,{steps:256,adj:z});if(v==="rep"||v==="mix")return {a,b,t,v,z};
  }
 }
 return {a,b,t,v:"fail",Y};
}


// Pure split: one packet each of d+1, d+2 and a partition of the remaining labels.
function split(a,b,c,R,sig,k){
 const m=Math.floor(R/a), h=R-a*m;
 const M=i=>m+Math.floor((i+1)*h/a)-Math.floor(i*h/a),K=i=>b-M(i),d=i=>M(i)+M(i+1)-b,ell=g=>c-M(g)-M(g-1),N=g=>R-M(g)-M(g-1)
 let low=-1e30,hi=1e30,carry=0;
 for(let i=0;i<a;i++){
   let q=d(i),u=M(i),g=i+k,e=ell(g),w=ell(g+1),width=K(g);
   if(q<2||width<=0||Math.min(e,w)<q+2)return false;
   let z=u-2*q-3;
   if(z<0||Math.floor(z/(q+1))<Math.ceil(z/Math.min(e,w)))return false;
   let del=Math.floor((g+1)*sig/a)-Math.floor(g*sig/a);
   carry+=u*q-width*e+N(g)-del;
   low=Math.max(low,2-carry);hi=Math.min(hi,u*q-2-carry);
   if(hi<low||N(g)-M(i)-M(i-1)-del<e*(Math.max(q,d(i-1))+1))return false;
 }
 if(carry!==0)throw Error('carry');
 return true;
}

// Shifted repeat. Return a witness, not just search success.
function alt(a,b,t){
 const L=a+b-2,c=L+t,R=Math.ceil(a*b*c/(L+c)),E=a*b-R,sig=R*L-c*E;
 let m=Math.floor(R/a),h=R-a*m,D=2*m-b;
 const M=[],K=[],d=[],e=[],N=[],X=[];
 for(let i=0;i<a;i++)M[i]=Math.floor((i+1)*R/a)-Math.floor(i*R/a);
 for(let i=0;i<a;i++){
   K[i]=b-M[i];d[i]=M[i]+M[(i+1)%a]-b;
   e[i]=c-M[i]-M[(i+a-1)%a];N[i]=R+e[i]-c;X[i]=K[i]*e[i]-N[i];
 }
 if(D<=0||Math.min(...d)<2||Math.min(...e)<=0)return;
 let p=Array(a),r=Array(a),q=Array(a),z=Array(a),del=Array(a),A=Array(a),C=Array(a),Y=Array(a);
 let kp=b-m;
 for(let k=2;k<=a-3;k++){
   let ok=true;
   for(let i=0;i<a;i++){
     let g=(i+k)%a;
     if(d[i]>=Math.min(K[g],K[(g+1)%a])){ok=false;break}
     A[i]=M[i]*d[i]-X[g];
   }
   if(!ok)continue;
   for(let mode=0;mode<2;mode++){
      if(mode===0){
        let y=0;
        for(let i=a-1,iter=0;iter<2*a;i=(i+a-1)%a,iter++){
          C[i]=y;y=Math.max(0,y-A[i]);
        }
      }else{
        let y=0;
        for(let i=0;i<a;i++){
          let g=(i+k)%a;
          C[i]=y+=A[i]-(Math.floor((g+1)*sig/a)-Math.floor(g*sig/a));
        }
      }
      let l=-Math.min(...C);
      NEXT:for(let kk=l;kk<=l+Math.max(...d)*2;kk++){
        for(let i=0;i<a;i++){
           let g=(i+k)%a;
           Y[i]=C[i]+kk;q[i]=Math.floor(Y[i]/d[i]);r[i]=Y[i]%d[i];z[i]=+(r[i]>0);p[i]=M[i]-q[i]-z[i];
           if(Y[i]<0||p[i]<kp||p[i]<K[g]+3)continue NEXT;
           if(z[i]&&(p[i]<2*d[i]-r[i]||(p[i]-d[i]+r[i]<K[(g+1)%a]&&(p[i]<2*d[i]||K[(g+1)%a]-p[i]+d[i]-r[i]>d[(i+1)%a]+1))))continue NEXT;
        }
        for(let i=0;i<a;i++){
           let j=(i+a-1)%a,g=(i+k)%a;
           del[g]=A[i]-Y[i]+Y[j];
           if(del[g]<0)throw Error('delta');
           if(z[i]&&p[i]-d[i]+r[i]<K[(g+1)%a]&&p[(i+1)%a]<e[(g+1)%a])continue NEXT;
           let n=d[i]+1, P=p[i]+z[i],Q=q[j],B=K[g],L=e[g],l2=L-Q-z[j],delta=N[g]-P-Q-z[j]-del[g];
           if(delta<0||l2<=0||2*P>5*l2||p[i]<B+(P<=2*l2?3:5))continue NEXT;
           if(delta<(a-3)*B){
              let v=Math.ceil((B*L-p[i]*n)/L);
              if(L>p[i]||v<0||delta<(a-3)*v||p.some((pu,u)=>pu<2*d[u]+v))continue NEXT;
           }
           if(B*l2<P*n&&!(B>n&&p[i]-L>=3*Q+1&&delta>=r[i]+Q*(n-d[j])))continue NEXT;
        }
        return [k,Y,del];
      }
   }
 }
}

function runT(a,lo,hi){
 let counts={},fail=[];
 for(let b=lo;b<=hi;b++){
  let L=a+b-2;
  for(let t=5;t<=L-6;t++){
   let c=L+t,R=Math.ceil(a*b*c/(L+c)),E=a*b-R,sig=R*L-c*E;
   let j=1;while(j+1<a&&(j+1)*(L-j)<=E)j++;
   let flag;
   if(E<=j*L)flag='canonical';
   else if(R%a===0)flag='div';
   else if(R===Math.ceil(a*(2*b+t)/4)&&b>=3*t+8)flag='four';
   else if(split(a,b,c,R,sig,2))flag='split';
   else{
     flag=sieve(a,b,c,{steps:20});
     if(flag==='fail'||flag==='zero'){
       if(t<=15){
         for(let k=3;k<=a-2;k++)if(split(a,b,c,R,sig,k)){flag='shift_split';break}
       }else if(alt(a,b,t))flag='shift_rep';
     }
     if(flag==='fail')for(let rot=0;rot<a&&flag==='fail';rot++)flag=sieve(a,b,c,{steps:64,rot});
     if(flag==='fail'&&['rep','mix'].includes(targeted(a,b,t).v))flag='charged';
     if(flag==='fail'||flag==='zero'){flag='fail';fail.push([b,t]);}
   }
   counts[flag]=(counts[flag]||0)+1;
  }
 }
 return {a,lo,hi,counts,fail};
}
for(let a=12;a<=24;a++)console.log(JSON.stringify(runT(a,65,599)));
