// Node.js: node replay.js OriginalMarks.json; exact modular elimination
const fs=require('fs'),certs=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
for(const z of certs){
 const dims=[2,z.a,z.b,z.c],p=z.p,mod=z.mod,N=dims.reduce((x,y)=>x*y,1),marks=z.marks;
 const coords=Array.from({length:N},(_,i)=>{let q=[];for(let d=3;d>=0;d--){q[d]=i%dims[d];i=Math.floor(i/dims[d]);}return q});
 const inv=Array(mod);inv[1]=1;for(let i=2;i<mod;i++)inv[i]=(mod-Math.floor(mod/i)*inv[mod%i]%mod)%mod;
 const piv=Array(N).fill(null);let rank=0,cols=0;
 for(const mark of marks)for(let f=0;f<4;f++)for(let u=0;u<dims[f];u++){
  if(f>0&&!u)continue;
  const col=Int32Array.from(coords,q=>{if(q[f]!==u)return 0;let x=1;for(let g=0;g<4;g++)if(g!==f)x=x*mark[g][q[g]]%mod;return x;});cols++;
  for(let k=0;k<N;k++){let x=col[k];if(!x)continue;if(!piv[k]){for(let l=k;l<N;l++)col[l]=col[l]*inv[x]%mod;piv[k]=col;rank++;break;}for(let l=k;l<N;l++){let y=col[l]-x*piv[k][l]%mod;if(y<0)y+=mod;col[l]=y;}}
 }
 if(rank!==N||marks.length!==p)throw Error('certificate failure');console.log(JSON.stringify({dims,p,N,cols,rank,mod}));
}