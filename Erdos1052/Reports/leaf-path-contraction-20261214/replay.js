function verify(){
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],mul=(a,b)=>[a[0]*b[0]+5n*a[1]*b[1],a[0]*b[1]+a[1]*b[0]],scale=(k,a)=>[k*a[0],k*a[1]];
 function sign([a,b]){if(a===0n)return b<0n?-1:b>0n?1:0;if(b===0n)return a<0n?-1:1;if((a>0n)===(b>0n))return a>0n?1:-1;let z=a*a-5n*b*b;return (z>0n?1:z<0n?-1:0)*(a>0n?1:-1)}
 const ge=(a,b)=>sign(sub(a,b))>=0;
 const W=(x,y)=>{let l=BigInt(Math.min(x,y)),h=BigInt(Math.max(x,y));return [2n*h-l,l]};
 let counts={triples:0,row_losses:0,base_packets:0,budget_profiles:0};
 function dfs(x,y,c,prev,dep,start){
 if(dep===3){if(!ge(mul([13n,7n],start),scale(7n,W(x,y))))throw Error("triple");counts.triples++;return}
 for(let p=0;p<2;p++){let u=p===0?x:y,t=p===0?y:x;for(let m=u-c;m<=u-c+t;m++)for(let d=0;d<=t-(m-u+c);d++)for(let h=0;h<=t-(m-u+c)-d;h++){
 if(prev&&prev.h>Math.max(prev.d,prev.m+d))continue;
 let xx=x+(p===0?h:0),yy=y+(p===1?h:0);
 if(!ge(mul([1n,1n],W(x,y)),scale(2n,W(xx,yy))))throw Error("row");
 counts.row_losses++;dfs(xx,yy,c,{h,d,m},dep+1,start);
 }}}
 for(let x=1;x<=3;x++)for(let y=1;y<=3;y++)dfs(x,y,1,null,0,W(x,y));
 const pow=(p,e)=>BigInt(p)**BigInt(e), val=(x,p)=>{let k=0,b=BigInt(p);while(x%b===0n){x/=b;k++}return k};
 for(const [b,path,H0,Y0] of [[1,[3],0,2],[2,[13,7],0,4],[4,[313,157,79],1,6]]){
 if(pow(5,b)+1n!==2n*BigInt(path[0]))throw Error("base");let H=0,Y=0;for(let j=0;j<path.length;j++){let v=BigInt(path[j]+1),h=val(v,5),y=val(v,2);H+=h;Y+=y;if(v/(pow(5,h)*pow(2,y))!==BigInt(path[j+1]||1))throw Error("path")}
 if(H!==H0||Y!==Y0)throw Error("charge");counts.base_packets++;}
 for(let Z=1;Z<=10;Z++)for(let D=0;D<4;D++)for(let U=0;U<=20;U++)for(let U0=Math.max(0,U-10);U0<=Math.min(U,10);U0++){let U1=U-U0,H0=U0*(Z+D),H1=U1*(Z+H0+D),N=Z+H0+H1;if(N!==Z+(Z+D)*(U+U0*U1)||4*N>4*Z+(Z+D)*(4*U+U*U))throw Error("budget");counts.budget_profiles++}
 return counts;
}
console.log(JSON.stringify(verify()));
