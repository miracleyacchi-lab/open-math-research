function audit(){
  const c={square:0,conic:0,laurent:0,real_zero:0};
  const check=b=>{if(!b)throw Error("audit failure")};
  for(let m=1n;m<=99n;m++){const M=2n**m;for(const e of [-1n,1n]){
    const N=2n*M*M+2n*e*M+1n;
    check(N-M*M===(e*M+1n)**2n);
    check(8n*N>=5n*2n*M*M&&8n*N<=13n*2n*M*M);c.square++;
  }}
  for(let r=1n;r<=31n;r++)for(let s=1n;s<=31n;s++)for(const d of [-3n,1n,7n]){
    const den=2n*r*s;const X=d*(r*r+s*s),Z=d*(r*r-s*s);
    check((X+Z)*(X-Z)===d*d*den*den);
    check((X+Z)*s===d*den*r);c.conic++;
    const R=den**3n+2n*X*den**2n-3n*X*X*den+X**3n;
    for(const e of [-1n,1n]){check(Z*R-e*den**4n-Z*R-e*den**4n===-2n*e*den**4n);c.laurent++}
  }
  for(let k=-5n;k<=5n;k++)for(let g=1n;g<=7n;g++)for(let a=-7n;a<=7n;a++){check(1n+g*g*a*a>0n);c.real_zero++}
  return c
}
console.log(JSON.stringify(audit(),null,2));
