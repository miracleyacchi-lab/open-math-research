function tinyProfiles(){
 let total=0,passed=0,exceptional=[];
 for(let a=9;a<=24;a++)for(let D=0;D<=7;D++)for(let y=1;y<=4;y++)for(let h=1;h<a;h++){
   let t=2*D+y,e=a*y-4*h;if(t<3||e<=0||e*(1200+2*a-4+t)>a*t*(2*a-4+t))continue;
   let A=Array.from({length:a},(_,i)=>i),u=i=>Math.floor((i+1)*h/a)-Math.floor(i*h/a),d=i=>D+u(i)+u(i+1),F=i=>-((i+1)*h%a)-2*((i+2)*h%a)-((i+3)*h%a),M=300,need=D+a+2;
   total++;
   if(A.every(i=>d(i)>=2&&A.every(j=>M*(a*d(i)-F(i)+F(j))>=a*((t+a+2)+(d(i)+d(j))*need)))){passed++;continue}
   if(a<15||D>2)throw Error("outside "+[a,D,y,h]);
   let W=[],add=(x,n)=>{for(let j=0;j<n;j++)W.push(x)};
   if(y===1){for(let j=0;j<h;j++)W.push(1,0);add(0,a-W.length)}
   if(y===2){let r=Math.floor(4*a/25);for(let j=1;j<r;j++)W.push(1,0);add(1,h-r+1);add(0,a-h-r+1)}
   if(y===3){for(let j=0;j<a-h;j++)W.push(0,1);add(1,a-W.length)}
   if(y===4){for(let j=0;j<Math.floor(a/3);j++)W.push(0,j<a-h?1:2,1);add(1,a-W.length)}
   if(W.length!==a||W.reduce((x,y)=>x+y,0)!==h)throw Error("word");
   let S=A.map(i=>W[i]+W[(i+1)%a]),sizes=A.map(i=>D+S[i]),lo=Math.min(...sizes),hi=Math.max(...sizes),H=a*D+2*h;
   if(lo<1||hi-lo<1||hi-lo>2)throw Error("sizes");
   if(hi>5||lo>3||a<15||Math.max(...S)>3||Math.min(...S)<0)throw Error("profile");
   let ok=true,issues=[];
   for(let k=lo;k<=hi;k++){
     let n=sizes.filter(z=>z===k).length,p=k+1;
     if(n<3||M<(a-2)*p)throw Error("count");
     for(let g of A){
       let s=S[(g+a-1)%a],B=D+y-s,ell=B+a-2;
       if(B<1||B>lo+2||ell>28||ell-hi-1<3||-(D+W[g])*ell-h+s>0)throw Error("length");
       let lowNum=n*(M*B-(D+W[g])*ell-h+s)*M,lowDen=H*(M+2);
       let upNum=n*(M+2)*(M*(a*B+4)+a*(s+1)+2*a-4+t-2*D),upDen=H*M*a;
       if(lowNum<(n*p+6)*lowDen||2*(upNum+6*upDen)>(n*(M-(a-2)*p)-M-2)*upDen||
         (upNum+6*upDen)>(n*(M-(a-2)*p)-2*(M+2))*upDen) {
          ok=false;issues.push([k,g,n,lowNum/lowDen-6-n*p,upNum/upDen+6])
       }
     }
   }
   if(!ok)throw Error("gate "+[a,D,y,h]+JSON.stringify(issues[0]));
   exceptional.push([a,D,y,h]);
 }
 return {total,passed,exceptional}
}

console.log(JSON.stringify(tinyProfiles()));
