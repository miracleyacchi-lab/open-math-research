function replay(){
 const g=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a};
 const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}let d=g(a,b);return [a/d,b/d]};
 const A=(x,y)=>Q(x[0]*y[1]+x[1]*y[0],x[1]*y[1]), N=x=>Q(-x[0],x[1]), S=(x,y)=>A(x,N(y)), M=(x,y)=>Q(x[0]*y[0],x[1]*y[1]), D=(x,y)=>Q(x[0]*y[1],x[1]*y[0]), W=(x,i)=>Q(x[0]**BigInt(i),x[1]**BigInt(i)), one=Q(1);
 const prod=xs=>xs.reduce(M,one), sum=xs=>xs.reduce(A,Q(0)), inv=x=>D(one,x), grid=xs=>prod(xs.map(x=>inv(S(one,x))));
 const P=M(grid(Array.from({length:8},(_,i)=>Q(1,4n**BigInt(i+1)))),Q(3n*4n**8n,3n*4n**8n-1n));
 const c7=Q(8*14*26*200,7*13*25*198),c127=Q(128*1016,127*1014);
 const pr=prod([P,c7,Q(3,4),c127,Q(63,64)]),p5=prod([P,Q(48,51),c127,Q(63,64)]),p57=prod([P,Q(3,4),c127,Q(63,64)]),f=Q(257,256);
 const U=x=>A(A(one,x),D(W(x,2),M(Q(2),S(one,D(x,Q(3))))));
 const rows=[];
 for(const a of [2,4,6]) rows.push(M(A(one,Q(1,2**a)),prod(Array.from({length:a+1},(_,i)=>Q(6*(i+1)+2,6*(i+1)+1)))));
 let s=Q(1,5),m=Q(1,11),c=Q(241,240);
 let L=A(M(Q(4,3),S(U(Q(21,100)),one)),D(prod([Q(8,15),c,s,m]),M(S(one,m),S(one,prod([c,s,m])))));
 rows.push(prod([f,pr,U(A(L,M(m,s)))]));
 let xs=[];s=Q(1,4);for(let j=0;j<8;j++)for(let w=1;w<=8;w++)xs.push(W(s,j+w));
 let T=S(Q(4,9),sum(xs)); rows.push(prod([f,P,Q(3,4),A(one,W(s,2)),grid(xs),inv(S(one,T))]));
 let t=Q(1,23);rows.push(prod([f,p5,Q(36,29),Q(26,25),A(one,W(t,2)),inv(S(one,D(M(Q(5,2),t),S(one,t))))]));
 for(const q of [7,11,13]){
  xs=[];for(let w=0;w<=5;w++)for(let v=0;v<=5;v++)if(w+v){let u=5n**BigInt(w)*BigInt(q)**BigInt(v),d=u%3n===1n?1n:2n;for(let j=0;j<6;j++)xs.push(Q(1,d*4n**BigInt(j)*u));}
  const a=S(Q(5*q,4*(q-1)),one),b=S(Q(5*q,6*(q-(q%3===1?1:-1))),one);
  T=S(A(a,D(b,Q(3))),sum(xs));
  rows.push(prod([f,q===7?p57:p5,Q(26,25),A(one,Q(1,q*q)),grid(xs),inv(S(one,T))]));
 }
 return rows.map((x,i)=>{if(!(x[0]<2n*x[1]&&x[1]>0n))throw Error("failed "+i);const n=(x[0]*1000000000n+x[1]-1n)/x[1];return `${i+1}: ${n/1000000000n}.${String(n%1000000000n).padStart(9,"0")} < 2`}).join("\n")+"\nPASS 9\n";
}
console.log(replay().trimEnd());
