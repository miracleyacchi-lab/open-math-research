const audit = function audit(){
  let count=0,positive=0,negative=0,zero=0;
  const abs=x=>x<0n?-x:x;
  const prod=xs=>xs.reduce((a,b)=>a*b,1n);
  let state=1052n; const next=(m)=>{state=(state*48271n)%2147483647n;return state%m};
  for(let r=2;r<=8;r++)for(let j=0;j<1000;j++){
    const A=1n<<BigInt(5+j%51), Q=1n+next(23n), n=next(Q+1n);
    const den=[],num=[];
    for(let i=0;i<r;i++){let s=3n+2n*next(60n),D=next(A);if(j%2===0){D=n*A/Q+next(21n)-10n;D=D<0n?0n:D>=A?A-1n:D;}den.push(A*(Q*s-n));num.push(D*Q-n*A);}
    const K=prod(den),U=num.map((x,i)=>x*(K/den[i])),sum=U.reduce((a,b)=>a+b,0n),M=U.map(abs).reduce((a,b)=>a>b?a:b);
    if(2n*M>K)throw Error("u bound");
    const P=prod(U.map(x=>K-x))-K**BigInt(r);
    if(abs(sum*K**BigInt(r-1)+P)>((1n<<BigInt(r))-BigInt(r)-1n)*M*M*K**BigInt(r-2))throw Error("Taylor remainder");
    if(P>0n){if(sum>=0n)throw Error("tangent strict sign");positive++}else if(P<0n)negative++;else zero++;
    count++;
  }return {controls:count,positive,negative,zero};
};
console.log(JSON.stringify(audit(), null, 2));
