const p=1009;
function full(A,B,C,seed=16861529) {
const r=A*B-2*(A+B-2)-1, rows=A*B*C, cols=r*(A+B+C), a=Array.from({length:rows},()=>new Uint16Array(cols)), inverse=Array(p).fill(0); inverse[1]=1;for(let i=2;i<p;i++)inverse[i]=p-(Math.floor(p/i)*inverse[p%i])%p;
function rand(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return 1+(seed>>>0)%(p-1)}
for(let s=0;s<r;s++) {const X=Array.from({length:A},rand),Y=Array.from({length:B},rand),Z=Array.from({length:C},rand),o=s*(A+B+C);
for(let i=0;i<A;i++)for(let j=0;j<B;j++)for(let k=0;k<C;k++){const m=a[(i*B+j)*C+k];m[o+i]=Y[j]*Z[k]%p;m[o+A+j]=X[i]*Z[k]%p;m[o+A+B+k]=X[i]*Y[j]%p;}}
let h=0,det=1;const piv=[];
for(let j=0;j<cols&&h<rows;j++){
let loc=h;while(loc<rows&&a[loc][j]===0)loc++;
if(loc===rows)continue;
if(loc!==h){const tmp=a[h];a[h]=a[loc];a[loc]=tmp;det=p-det;}
const b=a[h],bj=b[j]; det=det*bj%p;
const inv=inverse[bj];for(let k=j;k<cols;k++)b[k]=b[k]*inv%p;
for(let i=h+1;i<rows;i++){const ai=a[i],m=ai[j];if(!m)continue;ai[j]=0;for(let k=j+1;k<cols;k++)ai[k]=(ai[k]+(p-m)*b[k])%p}
piv.push(j);h++;
}
return [A,B,C,r,rows,h,det,piv.reduce((z,x)=>((Math.imul(z,1664525)^x)>>>0),0)]
}
const cases=[[5,10,11],[5,12,14],[5,14,17],[6,6,7],[6,7,9],[6,8,11],[6,9,13],[7,7,11]];
console.log(JSON.stringify(cases.map(x=>full(...x))));
