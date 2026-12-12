function check(){
 const A=(x,b=1)=>[BigInt(x),BigInt(b)], mul=(x,y)=>[x[0]*y[0],x[1]*y[1]], add=(x,y)=>[x[0]*y[1]+y[0]*x[1],x[1]*y[1]], sub=(x,y)=>[x[0]*y[1]-y[0]*x[1],x[1]*y[1]], prod=(...x)=>x.reduce(mul,A(1)), lt=(x,y)=>x[0]*y[1]<y[0]*x[1], eq=(x,y)=>x[0]*y[1]===y[0]*x[1], assert=b=>{if(!b)throw Error("check failure");};
 const prime=Array(80000).fill(true);prime[0]=prime[1]=false;for(let p=2;p*p<80000;p++)if(prime[p])for(let j=p*p;j<80000;j+=p)prime[j]=false;
 const pp=new Set();for(let p=2;p<80000;p++)if(prime[p])for(let j=p;j<80000;j*=p)pp.add(j);
 for(const [x,h,want] of [[127,7,[]],[7,4,[13,27]],[13,6,[25,103]],[103,2,[]]])assert(JSON.stringify(Array.from({length:h},(_,i)=>x*2**(i+1)-1).filter(x=>pp.has(x)))===JSON.stringify(want));
 for(const [x,cut,want] of [[7,16,[13]],[13,8,[]],[31,20,[61]],[61,8,[]],[127,20,[]]]){let got=[];for(let h=1;2**h<cut;h++)for(let w=0;2**h*5**w<cut;w++){let y=x*2**h*5**w-1;if(prime[y])got.push(y)}assert(JSON.stringify(got)===JSON.stringify(want));}
 const T=A(12285,12281),p127=prod(A(128,127),A(16256,16255),T),p31=mul(A(16,15),p127),p7=mul(A(4,3),p31),C=A(1000000n*998001n,999999n*996001n);
 const rows=[prod(A(5,4),p7),prod(A(33,32),A(4,3),p7),prod(A(257,256),A(4,3),A(42,41),p7),prod(A(1025,1024),A(8,5),p31),prod(A(1025,1024),A(8,5),A(8,7),A(112,111),p31),prod(A(1025,1024),A(8,5),A(8,7),A(14,13),A(832,831),p127),prod(A(1025,1024),A(8,5),A(8,7),A(14,13),A(104,103),A(412,411),T)];
 let max=A(0);for(const r of rows){const v=mul(r,C);assert(lt(v,A(2)));if(lt(max,v))max=v;}assert(eq(max,A(36863100000000n,18433455639467n)));
 assert(lt(A(2),prod(A(8,5),A(8,7),A(14,13),A(32,31))));assert(lt(A(2),prod(A(8,5),A(8,7),A(14,13),A(104,103),A(128,127))));
 const P=prod(A(64,51),A(32,31),A(62,61),A(244,243),A(128,127),A(1270,1269),T),cap=prod(A(129,128),add(A(1),A(1,5n**41n)),A(4,3),P);
 assert(lt(A(1,20),mul(A(1,2),sub(A(1),mul(cap,A(1,2))))));assert(lt(A(1,28),mul(A(1,2),sub(A(1),prod(cap,A(30,29),A(1,2))))));
 let M=[];for(let h=1;h<=8;h++)for(let w=1;w<=4;w++){let z=2**h*5**w-1;if(z!==19&&prime[z])M.push(z)}M.sort((a,b)=>a-b);assert(JSON.stringify(M)===JSON.stringify([79,199,499,1249,1279,1999,4999,79999]));
 let sum=M.reduce((s,z)=>add(s,A(1,z-1)),A(0));sum=add(sum,prod(A(5,4),add(A(1,1024),A(1,2500))));assert(lt(sum,A(1,28)));
 let r=1;for(let i=1;i<=100;i++){r=r*2%125;assert((r===1)===(i===100));}assert(2n**10n%41n===40n&&2n**50n%101n===100n);
 for(const [a,nums] of [[1,[3]],[2,[5,3]],[6,[5,13,3,7]]]){let z=[2**a,...nums];assert(z.reduce((t,v)=>t*BigInt(v+1),1n)===2n*z.reduce((t,v)=>t*BigInt(v),1n));}
 return "PASS: 7 sparse caps, 2 single-five thresholds, 32 mixed labels, order checks, 3 balances; exact sieve and integer cross-products";
}
console.log(check());
