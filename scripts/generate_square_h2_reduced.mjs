// Reproduce retained normalized even-square plans. No new coefficient search.
function range(n){return Array.from({length:n},(_,i)=>i)}

function mod(x){return (x%1009+1009)%1009}

function parsePlan(s){
 const val=k=>{let m=s.match(new RegExp("\\b"+k+" := (\\d+)"));if(!m)throw Error("missing "+k);return Number(m[1])};
 const arr=k=>{let m=s.match(new RegExp("\\b"+k+" := ([^\\n}]+)"));if(!m)throw Error("missing "+k);return JSON.parse(m[1].trim().replaceAll("#","").replaceAll("(","[").replaceAll(")","]"))};
 const p={a:val("a"),m:val("m"),r:val("r"),ks:arr("ks"),out:arr("outgoing"),swaps:arr("swaps")};
 if(p.a%2||p.ks.length!==p.a/2||p.out.length!==p.ks.length||(p.swaps.length!==0&&p.swaps.length!==p.ks.length)||p.ks.reduce((s,n)=>s+n,0)!==p.r||p.r!==Math.ceil(p.a*p.m*p.m/(p.a+2*p.m-2))||p.ks.some(k=>k<0||k>p.m)||p.out[p.out.length-1].length)throw Error("invalid plan dimensions");
 return p
}

function rng(seed){
 const T=1n<<32n,U=1n<<64n,W=1n<<128n,M=47026247687942121848144207491837523525n;
 let h=0x43b0d7e5n,p=[];
 function hash(v){let x=v^h;h=h*0x931e8875n%T;x=x*h%T;return x^(x/65536n)}
 function mix(x,y){let z=(0xca01f9ddn*x%T+T-0x4973f715n*y%T)%T;return z^(z/65536n)}
 for(let i=0;i<4;i++)p.push(hash(i===0?BigInt(seed)%T:0n));
 for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(i!==j)p[j]=mix(p[j],hash(p[i]));
 h=0x8b51f9ddn;let a=[];for(let i=0;i<8;i++){let x=p[i%4]^h;h=h*0x58f38dedn%T;let v=x*h%T;a.push(v^(v/65536n))}
 let w=range(4).map(i=>a[2*i]+T*a[2*i+1]),inc=(2n*(w[2]*U+w[3])+1n)%W,state=((inc+w[0]*U+w[1])*M+inc)%W,cache=null;
 function raw(){if(cache!==null){let x=cache;cache=null;return x}state=(state*M+inc)%W;let u=((state/U)^state)%U,rot=state/(1n<<122n),y=rot===0n?u:(u/(1n<<rot)+u*(1n<<(64n-rot)))%U;cache=y/T;return y%T}
 function bounded(n){let b=BigInt(n);for(let k=0;k<64;k++){let z=raw()*b;if(z%T>=(T-b)%b)return Number(z/T)}return 0}
 return {choice(k){let a=[];for(let j=0;j<k;j++){let i=996-k+j,v=bounded(i+1);a.push(a.includes(v)?i:v)}for(let j=0;j<k-1;j++){let i=k-1-j,v=bounded(i+1);[a[i],a[v]]=[a[v],a[i]]}return a.map(x=>x+1)},draw:n=>range(n).map(()=>bounded(996)+1)}
}

function layout(p){
 const starts=p.ks.map((_,i)=>p.ks.slice(0,i).reduce((s,x)=>s+x,0));
 const gs=i=>{let x=p.out[i-1]??[],n=p.ks[i]-x.reduce((s,t)=>s+t,0);if(n<0)throw Error("outgoing group exceeds next block");return [...x,...Array(n).fill(1)]};
 let L={owners:[],groups:[],scales:[]};
 for(let i=0;i<p.ks.length;i++)for(let g of gs(i)){if(!Number.isInteger(g)||g<1)throw Error("group size");let start=L.groups.length;for(let j=0;j<g;j++){L.owners.push(i);L.groups.push(start);L.scales.push(j)}}
 return {L,starts,gs}
}

function deriveBlock(p,i){
 let {a,m,r,ks,out,swaps}=p,{L,starts,gs}=layout(p),k=ks[i],og=gs(i),o=out[i];
 let own=range(k).map(j=>starts[i]+j),ol=range(o.reduce((s,x)=>s+x,0)).map(j=>starts[i+1]+j),ext=[...ol,...range(r).filter(j=>!own.includes(j)&&!ol.includes(j))];
 let g=rng(2026120919+a*100003+m*97+i),ts=g.choice(og.length),y=g.draw((r-k)*m),z=g.draw((r-k)*m),w=g.draw(2*o.length),rx=Array(2*r).fill(0),sx=Array(2*r).fill(0),yy=Array(r*m).fill(0),zz=Array(r*m).fill(0),slopes=[],start=starts[i];
 for(let j=0;j<og.length;j++){rx[2*start]=1;rx[2*start+1]=ts[j];slopes.push(...Array(og[j]).fill(ts[j]));start+=og[j]}
 start=starts[i+1];for(let j=0;j<o.length;j++){sx[2*start]=w[2*j];sx[2*start+1]=w[2*j+1];start+=o[j]}
 for(let j=0;j<k;j++)yy[own[j]*m+j]=zz[own[j]*m+j]=1;
 for(let j=0;j<ext.length;j++)for(let l=0;l<m;l++){yy[ext[j]*m+l]=y[j*m+l];zz[ext[j]*m+l]=z[j*m+l]}
 let coords=[];for(let j=0;j<m;j++)for(let l=0;l<m;l++){let q=j*m+l;if(j<k&&l<k&&(j===l||slopes[j]!==slopes[l]))continue;if(j<k||l<k)coords.push(m*m+q);else coords.push(q,m*m+q)}
 let c=2+2*m,eqs=[...ext.map(t=>t*c),...ext.map(t=>t*c+1)];start=starts[i+1];
 for(let g of o){for(let j=0;j<g;j++)for(let l=0;l<g;l++)if(j!==l)eqs.push(r*c+(start+j)*r+start+l);start+=g}
 for(let [u,v] of swaps[i]){if(u<0||v<0||u>=eqs.length||v>=eqs.length)throw Error("invalid retained swap");[eqs[u],eqs[v]]=[eqs[v],eqs[u]]}
 if(eqs.length<coords.length)throw Error("too few equations");
 return {L,D:{rx,sx,yy,zz,own,coords,columns:eqs.slice(0,coords.length),pivots:range(coords.length),slopes}}
}

function auditShape(p,L,d,b){
 let m=p.m,k=d.own.length,active=[];for(let a=0;a<2;a++)for(let j=0;j<m;j++)for(let l=0;l<m;l++)if((!(j<k&&l<k)||(j!==l&&d.slopes[j]===d.slopes[l]))&&(!(j<k||l<k)||a===1))active.push(a*m*m+j*m+l);
 if(new Set(d.coords).size!==d.coords.length||JSON.stringify([...d.coords].sort((a,b)=>a-b))!==JSON.stringify(active))throw Error("coverage mismatch");
 for(let j=0;j<k;j++){let t=d.own[j];if(L.owners[t]!==b||d.rx[2*L.groups[t]]!==1)throw Error("own normalization");for(let l=0;l<m;l++)if(d.yy[t*m+l]!==+(l===j)||d.zz[t*m+l]!==+(l===j))throw Error("long-axis normalization")}
}

function matrix(p,L,d,b){
 let {r,m}=p,k=d.own.length,x=(t,a)=>L.owners[t]===b?d.rx[2*L.groups[t]+a]:L.owners[t]===b+1?L.scales[t]*d.sx[2*L.groups[t]+a]:0;
 const entry=(c,a,j,l)=>{let w=2+2*m;if(c<r*w){let t=Math.floor(c/w),u=c%w;if(u<2)return u===a?d.yy[t*m+j]*d.zz[t*m+l]:0;if(u<2+m)return L.owners[t]===b&&u-2===j?x(t,a)*d.zz[t*m+l]:0;return L.owners[t]===b&&u-2-m===l?x(t,a)*d.yy[t*m+j]:0}let t=Math.floor((c-r*w)/r),u=(c-r*w)%r;return L.owners[t]===b+1&&L.owners[u]===b+1&&L.groups[t]===L.groups[u]?(x(t,a)-x(u,a))*d.yy[u*m+j]*d.zz[t*m+l]:0};
 return d.columns.map(c=>Uint16Array.from(d.coords,q=>{let a=Math.floor(q/(m*m)),j=Math.floor(q/m)%m,l=q%m;return mod(entry(c,a,j,l)-((j<k||l<k)?d.slopes[j<k?j:l]*entry(c,0,j,l):0))}))
}

function inverse(A){
 let n=A.length,B=A.map((row,i)=>{let x=new Uint16Array(2*n);x.set(row);x[n+i]=1;return x}),iv=new Uint16Array(1009),lut=Array.from({length:1009},(_,i)=>Uint16Array.from(range(1009),j=>i*j%1009));iv[1]=1;for(let k=2;k<1009;k++)iv[k]=mod(-Math.floor(1009/k)*iv[1009%k]);
 for(let i=0;i<n;i++){
  let p=i;while(p<n&&!B[p][i])p++;if(p===n)throw Error("selected minor singular at pivot "+i);[B[i],B[p]]=[B[p],B[i]];
  let row=B[i],mult=lut[iv[row[i]]];for(let j=i;j<2*n;j++)row[j]=mult[row[j]];
  for(let k=0;k<n;k++)if(k!==i&&B[k][i]){let a=B[k],m=lut[a[i]];for(let j=i;j<2*n;j++){let z=a[j]-m[row[j]];a[j]=z<0?z+1009:z}}
 }
 let V=B.map(x=>x.slice(n));
 // Independently multiply the actual matrix against the returned inverse,
 // using unreduced integer dot products, not the elimination state.
 const cols=range(n).map(j=>Uint16Array.from(A,row=>row[j]));
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){let s=0,u=V[i],v=cols[j];for(let k=0;k<n;k++)s+=u[k]*v[k];if(s%1009!==+(i===j))throw Error("invalid modular inverse")}
 return V
}

function pack(row,b){let x=0n,base=BigInt(b);for(let j=row.length-1;j>=0;j--)x=x*base+BigInt(row[j]);return x.toString()}

function leanArray(a){return "#["+Array.from(a).join(",")+"]"}

function balanced(xs){if(xs.length===1)return xs[0];let k=xs.length>>1;return "("+balanced(xs.slice(0,k))+" ++ "+balanced(xs.slice(k))+")"}

function extendLiteralRows(flat,own,m){
 const basis=[],echelon=[],pivots=[],iv=Array(1009).fill(0);iv[1]=1;for(let k=2;k<1009;k++)iv[k]=mod(-Math.floor(1009/k)*iv[1009%k]);
 const candidates=[...own.map(t=>flat.slice(t*m,(t+1)*m)),...range(m).map(i=>range(m).map(j=>+(i===j)))];
 for(let k=0;k<candidates.length&&basis.length<m;k++){
  const v=candidates[k],u=Array.from(v);
  for(let i=0;i<echelon.length;i++){const z=u[pivots[i]],row=echelon[i];if(z)for(let j=0;j<m;j++)u[j]=mod(u[j]-z*row[j])}
  const q=u.findIndex(x=>x!==0);
  if(q<0){if(k<own.length)throw Error("dependent original own rows");continue}
  basis.push(Uint16Array.from(v));pivots.push(q);echelon.push(u.map(x=>x*iv[u[q]]%1009));
 }
 if(basis.length!==m)throw Error("basis completion");
 const V=inverse(basis),r=flat.length/m,out=Array(flat.length).fill(0);
 for(let t=0;t<r;t++)for(let j=0;j<m;j++){let sum=0;for(let k=0;k<m;k++)sum+=flat[t*m+k]*V[k][j];out[t*m+j]=sum%1009}
 return out
}

function selectReducedRows(A,codes,n){
 if(A.length<n||A.some(row=>row.length!==n))throw Error("invalid rectangular chart");
 const B=A.map(row=>Uint16Array.from(row)),order=codes.slice(),iv=new Uint16Array(1009),lut=Array.from({length:1009},(_,i)=>Uint16Array.from(range(1009),j=>i*j%1009));iv[1]=1;for(let k=2;k<1009;k++)iv[k]=mod(-Math.floor(1009/k)*iv[1009%k]);
 for(let i=0;i<n;i++){
  let p=i;while(p<B.length&&!B[p][i])p++;if(p===B.length)throw Error("literal residual rank failure "+i+"/"+n);
  [B[i],B[p]]=[B[p],B[i]];[order[i],order[p]]=[order[p],order[i]];
  const row=B[i],mul=lut[iv[row[i]]];for(let j=i;j<n;j++)row[j]=mul[row[j]];
  for(let k=i+1;k<B.length;k++){let a=B[k];if(!a[i])continue;const mult=lut[a[i]];for(let j=i;j<n;j++){let z=a[j]-mult[row[j]];a[j]=z<0?z+1009:z}}
 }
 return order.slice(0,n)
}

function deriveLiteralBlock(p,b){
 const {a,m,r,ks,out}=p,{L,starts,gs}=layout(p),g=rng(2026120911+a*100003+m),rawY=g.draw(r*m),rawZ=g.draw(r*m);
 let rx,sx,slopes;
 for(let i=0;i<=b;i++){
  let og=gs(i),ts=g.choice(og.length),w=g.draw(2*out[i].length);
  rx=Array(2*r).fill(0);sx=Array(2*r).fill(0);slopes=[];let j=starts[i];
  for(let k=0;k<og.length;k++){rx[2*j]=1;rx[2*j+1]=ts[k];slopes.push(...Array(og[k]).fill(ts[k]));j+=og[k]}
  j=starts[i+1];for(let k=0;k<out[i].length;k++){sx[2*j]=w[2*k];sx[2*j+1]=w[2*k+1];j+=out[i][k]}
 }
 const k=ks[b],own=range(k).map(j=>starts[b]+j),yy=extendLiteralRows(rawY,own,m),zz=extendLiteralRows(rawZ,own,m),coords=[];
 for(let j=0;j<m;j++)for(let l=0;l<m;l++){let q=j*m+l;if(j<k&&l<k&&(j===l||slopes[j]!==slopes[l]))continue;if(j<k||l<k)coords.push(m*m+q);else coords.push(q,m*m+q)}
 // Every candidate is an actual original radial or outgoing difference column.
 // Own radial and all own long arms vanish on this normalized conormal.
 const w=2+2*m,columns=[];for(let t=0;t<r;t++)if(L.owners[t]!==b)columns.push(t*w,t*w+1);
 let start=starts[b+1];for(let s of out[b]){for(let i=0;i<s;i++)for(let j=0;j<s;j++)if(i!==j)columns.push(r*w+(start+i)*r+start+j);start+=s}
 const D={rx,sx,yy,zz,own,coords,columns,pivots:range(coords.length),slopes};
 auditShape(p,L,D,b);
 D.columns=selectReducedRows(matrix(p,L,D,b),columns,coords.length);
 return {L,D}
}

function emit(p,b,L,d,A,V){
 const prefix="ResearchVerification.Friedland.SquareH2.",root=prefix+`GeneratedReduced${p.swaps.length===0?"Literal":""}${p.a}_${p.m}B${b}`,n=d.coords.length,m=p.m,r=p.r;
 let data=`import ${prefix}EvenReducedUnits\nimport ${prefix}ReducedCoverInverse\nimport ${prefix}PackedSquareUnit1009\nimport ${prefix}ReducedCompactFactors\nimport ${prefix}PackedChunkedRows1009\n\nnamespace ${root}\nopen Matrix EvenLiteralCertificate EvenReducedCertificate PackedRectangular1009 ReducedCompactFactors\n\n`;
 data+=`def L : Layout := ⟨${leanArray(L.owners)},${leanArray(L.groups)},${leanArray(L.scales)}⟩\n`;
 const fieldRows=k=>range(r).map(t=>pack(d[k].slice(t*m,(t+1)*m),1009));
 const inverseCodes=V.map(row=>pack(row,1009)),packedCodes=A.map(row=>pack(row,1016064*n+2));
 // Verify the packed factor representation independently of the emitter.
 for(let k of ["yy","zz"]){
   const rows=fieldRows(k);
   for(let t=0;t<r;t++){let x=BigInt(rows[t]);for(let j=0;j<m;j++){if(x%1009n!==BigInt(d[k][t*m+j]))throw Error("factor encoding");x/=1009n}if(x!==0n)throw Error("factor overflow")}
 }
 data+=`def yRows : Array ℕ := #[\n${fieldRows("yy").join(",\n")}\n]\ndef zRows : Array ℕ := #[\n${fieldRows("zz").join(",\n")}\n]\ndef Y : Fin ${r} → Fin ${m} → ℤ := packedFactor yRows\ndef Z : Fin ${r} → Fin ${m} → ℤ := packedFactor zRows\n`;
 data+=`def SD : ReducedData := ⟨⟨${leanArray(d.rx)},${leanArray(d.sx)},#[],#[],${leanArray(d.columns)},${leanArray(d.pivots)}⟩,${leanArray(d.own)},${leanArray(d.coords)}⟩\ndef D : ReducedData := withFactors SD Y Z\n`;
 data+=`def A : Matrix (Fin ${n}) (Fin ${n}) ℤ := EvenReducedCertificate.minor L D ${b} (by decide : 0 < ${r}) (by decide : 0 < ${m})\ndef fastA : Matrix (Fin ${n}) (Fin ${n}) ℤ := fastMinor L SD ${b} (by decide : 0 < ${r}) (by decide : 0 < ${m}) Y Z\ntheorem A_eq : A=fastA := minor_eq L SD ${b} (by decide : 0 < ${r}) (by decide : 0 < ${m}) Y Z\n`;
 // Bound the length of each arithmetic leaf. Large certificates use larger
 // segments only to keep transient source size reasonable; no proof omitted.
 const tile=n<=400?16:32,count=Math.ceil(n/tile),chunkNames=range(count).map(i=>"codesPart"+i);
 data+=`set_option maxRecDepth 100000 in\ndef inverseRows : Array ℕ := #[\n${inverseCodes.join(",\n")}\n]\n`;
 for(let i=0;i<count;i++)data+=`def ${chunkNames[i]} : List ℕ := [\n${packedCodes.slice(i*tile,(i+1)*tile).join(",\n")}\n]\n`;
 const listExpr=chunkNames.reduceRight((tail,h)=>tail===null?h:"("+h+" ++ "+tail+")",null);
 data+=`def codeValues : List ℕ := ${listExpr}\ndef codes : Array ℕ := codeValues.toArray\ndef V : Matrix (Fin ${n}) (Fin ${n}) (ZMod 1009) := packedMatrix inverseRows\ndef code (i : Fin ${n}) : ℕ := codes[i.val]?.getD 0\nend ${root}\n`;
 let rev=Array(2*m*m).fill(0);d.coords.forEach((q,j)=>rev[q]=j);
 // Cover depends only on original x factors, own labels and coordinates,
 // not on the very large y/z factors or the packed inverse data.
 const exactSlopes=range(m).map(j=>{
   let t=(d.own[j]??0)%r,g=L.groups[t];
   return L.owners[t]===b?d.rx[2*g+1]:
     L.owners[t]===b+1?L.scales[t]*d.sx[2*g+1]:0;
 });
 // Unit rows are validated as scalar base-1009 codes before emission.
 const yCodes=fieldRows("yy"),zCodes=fieldRows("zz");
 for(let j=0;j<d.own.length;j++){
   const t=d.own[j],want=(1009n**BigInt(j)).toString();
   if(!Number.isInteger(t)||t<0||t>=r||yCodes[t]!==want||zCodes[t]!==want)throw Error("packed own row "+j);
 }
 let norm=`import ${root}Data

namespace ${root}
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

-- Check the packed row once, rather than unfold the factor array for each digit.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem packedOwnRows (j : Fin ${m}) :
    j.val < SD.own.size →
      owner L (ownAt SD (by decide : 0 < ${r}) j) = ${b} ∧
      xInt L SD.factors ${b} (ownAt SD (by decide : 0 < ${r}) j) 0 = 1 ∧
      yRows[(ownAt SD (by decide : 0 < ${r}) j).val]?.getD 0 = 1009^j.val ∧
      zRows[(ownAt SD (by decide : 0 < ${r}) j).val]?.getD 0 = 1009^j.val := by
  fin_cases j <;> decide +kernel

-- This finite scalar identity contains no certificate arrays.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem unitDigits (j : Fin ${m}) :
    ∀ l : Fin ${m}, (((1009^j.val / 1009^l.val) % 1009 : ℕ) : ℤ) =
      (if l=j then 1 else 0) := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem norm : normalized L D ${b} ${r} ${m} (by decide) := by
  apply (normalized_iff L SD ${b} (by decide : 0 < ${r}) Y Z).mpr
  intro j hj
  obtain ⟨ho,hx,hy,hz⟩ := packedOwnRows j hj
  refine ⟨ho,hx,?_⟩
  intro l
  constructor
  · unfold Y packedFactor
    rw [hy]
    exact unitDigits j l
  · unfold Z packedFactor
    rw [hz]
    exact unitDigits j l

#print axioms norm
end ${root}
`;
 let cover=`import ${root}Data

namespace ${root}
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

private def slopes : Fin ${m} → ℤ :=
  fun j => (${leanArray(exactSlopes)} : Array ℤ)[j.val]?.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slope_eq : slope L SD ${b} (by decide : 0 < ${r}) = slopes := by
  funext j
  fin_cases j <;> decide +kernel

private def reverseIndex : Array ℕ := ${leanArray(rev)}
private def inv (q : Row ${m}) : Fin ${n} :=
  ⟨(reverseIndex[(rowCode ${m} q).val]?.getD 0) % ${n},Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : covers (r:=${r}) (m:=${m}) L D ${b} (by decide) (by decide) := by
  apply (covers_iff L SD ${b} (by decide : 0 < ${r}) (by decide : 0 < ${m}) Y Z).mpr
  apply ReducedCoverInverse.covers_of_inverse L SD ${b} (by decide) (by decide) inv
  · rw [slope_eq]
    change ∀ j : Fin ${n}, active ${d.own.length} slopes (coordAt SD (by decide : 0 < ${m}) j)
    intro j
    fin_cases j <;> decide +kernel
  · change ∀ j : Fin ${n}, inv (coordAt SD (by decide : 0 < ${m}) j) = j
    intro j
    fin_cases j <;> decide +kernel
  · rw [slope_eq]
    intro q
    rcases q with ⟨a,j,l⟩
    revert l
    fin_cases a <;> fin_cases j <;> decide +kernel

#print axioms cover
end ${root}
`;
 let shape=`import ${root}Norm
import ${root}Cover
`;

// Verify each original row in bounded chunks before packing its digits.
// Modulo n only handles padding in the final chunk; all genuine indices
// are covered by quotient/remainder. No external equality is trusted.
 let common=`import ${root}Data\n\nnamespace ${root}\nopen Matrix PackedRectangular1009\n\ndef chunkIndex (b : Fin ${Math.ceil(n/16)}) (k : Fin 16) : Fin ${n} :=\n  ⟨(16*b.val+k.val)%${n},Nat.mod_lt _ (by decide)⟩\n\ntheorem chunked_eq (f g : Fin ${n} → ℕ)\n    (h : ∀ b : Fin ${Math.ceil(n/16)},∀ k : Fin 16,f (chunkIndex b k)=g (chunkIndex b k)) : f=g := by\n  funext j\n  let b : Fin ${Math.ceil(n/16)} := ⟨j.val/16,by have hj := j.isLt; omega⟩\n  let k : Fin 16 := ⟨j.val%16,Nat.mod_lt _ (by decide)⟩\n  have he : chunkIndex b k=j := by\n    apply Fin.ext\n    change (16*(j.val/16)+j.val%16)%${n}=j.val\n    have hj := j.isLt\n    omega\n  simpa only [he] using h b k\n\ntheorem code_of_chunks (c : ℕ) (f g : Fin ${n} → ℕ)\n    (hc : c=PackedProduct.packNat (base ${n}) g)\n    (h : ∀ b : Fin ${Math.ceil(n/16)},∀ k : Fin 16,f (chunkIndex b k)=g (chunkIndex b k)) :\n    c=PackedProduct.packNat (base ${n}) f := by\n  rw [chunked_eq f g h]\n  exact hc\n\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem code_list : List.ofFn code=codeValues := by\n  have h : List.ofFn code=codes.toList := PackedChunkedRows1009.ofFn_getD ${n} codes (by decide +kernel)\n  simpa only [codes,List.toList_toArray] using h\n\nend ${root}\n`;
 let files={[root+"Data"]:data,[root+"Norm"]:norm,[root+"Cover"]:cover,[root+"Shape"]:shape,[root+"Common"]:common};
 const chunk=8,chunks=Math.ceil(n/chunk);
 for(let k=0;k<chunks;k++){
 let src=`import ${root}Common\n\nnamespace ${root}\nopen Matrix PackedRectangular1009\n\n`;
 for(let i=k*chunk;i<Math.min(n,(k+1)*chunk);i++){
  const v=BigInt(inverseCodes[i]),pv=packedCodes.map(BigInt),parts=[];
  let suffix=v;
  for(let t=0;t<count;t++){
    let w=suffix,h=0n;
    for(let j=t*tile;j<Math.min(n,(t+1)*tile);j++){h+=(w%1009n)*pv[j];w/=1009n}
    parts.push({v:suffix,w,h});suffix=w;
  }
  let sum=parts.reduce((s,x)=>s+x.h,0n),x=sum,base=BigInt(1016064*n+2);
  for(let j=0;j<n;j++){if((x%base)%1009n!==BigInt(+(i===j)))throw Error("bad packed row "+i);x/=base}
  if(x!==0n)throw Error("packed overflow");
  src+=`private def digits${i} : Array ℕ := ${leanArray(A[i])}\n\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem code${i} : code (${i} : Fin ${n})=PackedProduct.packNat (base ${n}) (fun j => ((A.map (Int.castRingHom (ZMod 1009))) ${i} j).val) := by\n  rw [A_eq]\n  apply code_of_chunks (g := fun j => digits${i}[j.val]?.getD 0)\n  · decide +kernel\n  · intro b\n    fin_cases b <;> decide +kernel\n\n`;
  for(let t=0;t<count;t++){
    src+=`set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem dot${i}_${t} : PackedChunkedRows1009.dotList 1009 ${chunkNames[t]} ${parts[t].v} = ${parts[t].h} := by\n  decide +kernel\n\n`;
  }
  src+=`set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem sum${i} : PackedChunkedRows1009.dotList 1009 codeValues ${v} = ${sum} := by\n`;
  src+=`  have tail${count-1} := dot${i}_${count-1}\n`;
  for(let t=count-2;t>=0;t--){
    src+=`  have tail${t} := PackedChunkedRows1009.append_value 1009 ${chunkNames[t]} _ ${parts[t].v} ${parts[t].w} ${parts[t].h} _ (by decide +kernel) dot${i}_${t} tail${t+1}\n`;
  }
  src+=`  exact tail0\n\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem prod${i} : rowCheck (1 : Matrix (Fin ${n}) (Fin ${n}) (ZMod 1009)) V code ${i} := by\n  unfold rowCheck V\n  rw [PackedChunkedRows1009.rowSum_eq inverseRows code _ codeValues code_list]\n  have hv : inverseRows[${i}]?.getD 0 = ${v} := by decide +kernel\n  change (Nat.digitsAppend (base ${n}) ${n} (PackedChunkedRows1009.dotList 1009 codeValues (inverseRows[${i}]?.getD 0))).map (fun x => x%1009)=_\n  rw [hv,sum${i}]\n  decide +kernel\n\n`;
 }
 src+=`end ${root}\n`;files[root+"Check"+k]=src
 }
 let end=range(chunks).map(k=>`import ${root}Check${k}`).join("\n")+`\nimport ${root}Shape\n\nnamespace ${root}\nopen Matrix PackedRectangular1009 EvenReducedCertificate\n\ntheorem codeOK (i : Fin ${n}) : code i=PackedProduct.packNat (base ${n}) (fun j => ((A.map (Int.castRingHom (ZMod 1009))) i j).val) := by\n  fin_cases i\n${range(n).map(i=>`  · exact code${i}`).join("\n")}\n\ntheorem prodOK (i : Fin ${n}) : rowCheck (1 : Matrix (Fin ${n}) (Fin ${n}) (ZMod 1009)) V code i := by\n  fin_cases i\n${range(n).map(i=>`  · exact prod${i}`).join("\n")}\n\ntheorem unit : IsUnit (A.map (Int.castRingHom ℂ)) :=\n  PackedSquareUnit1009.unit_of_rows A V code codeOK prodOK\n\n#print axioms unit\nend ${root}\n`;
 files[root+"Unit"]=end;
 return {root,n,files}
}

function regression(source){
 let p={a:10,m:16,r:64,ks:[12,13,13,13,13],out:[[3,3,3,3],[3,3,3],[2,2,2,2,2,2],[2,2,2],[]],swaps:[[],[],[],[],[]]};
 let {L,D}=deriveBlock(p,0);auditShape(p,L,D,0);
 let read=name=>{let m=source.match(new RegExp("def "+name+"\\s*:\\s*Array [^:=]+:=\\s*#\\[([^\\]]*)\\]"));if(!m)throw Error("missing retained array "+name);return m[1].split(",").filter(x=>x.trim()).map(Number)};
 for(let k of ["rx","sx","own","coords","columns","pivots"])if(JSON.stringify(D[k])!==JSON.stringify(read(k+"_0")))throw Error("retained regression "+k);
 for(let k of ["yy","zz"])if(JSON.stringify(D[k])!==JSON.stringify(range(8).flatMap(j=>read(k+"_"+128*j))))throw Error("retained regression "+k);
}


import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import {execFileSync} from "node:child_process";

const prefix="ResearchVerification/Friedland/SquareH2/";
function sha(s){return crypto.createHash("sha256").update(s).digest("hex")}
function main(){
 const args=process.argv.slice(2),at=k=>{let i=args.indexOf(k);return i<0?null:args[i+1]};
 const name=at("--case"),blockArg=at("--block"),auditOnly=args.includes("--audit-only");
 if(!/^Even(?:Literal)?Seeded\d+_\d+$/.test(name??""))throw Error("select an existing retained even plan");
 const literal=name.startsWith("EvenLiteralSeeded");
 const repo=path.resolve(at("--repo")??"."),base=path.join(repo,prefix);
 const input=fs.readFileSync(path.join(base,name+"Input.lean"),"utf8"),p=parsePlan(input);
 if(literal?p.swaps.length!==0:p.swaps.length!==p.ks.length)throw Error("unexpected retained swap schema");
 regression(fs.readFileSync(path.join(base,"EvenSeeded10_16Part0Literal.lean"),"utf8"));
 const chosen=blockArg===null?range(p.ks.length):[Number(blockArg)];
 if(chosen.some(b=>!Number.isInteger(b)||b<0||b>=p.ks.length))throw Error("invalid block");
 // Generated modules never replace active files. The default is audit only
 // when no --stage flag is supplied. Keep generated data out of git.
 const stage=args.includes("--stage")&&!auditOnly;
 const result={schema:"square-h2-generated-reduced-v1",commit:execFileSync("git",["rev-parse","HEAD"],{cwd:repo,encoding:"utf8"}).trim(),input:name,input_sha256:sha(input),blocks:[],files:{},status:"external_arithmetic_only"};
 let plans=[];
 for(let b of chosen){
  let {L,D}=literal?deriveLiteralBlock(p,b):deriveBlock(p,b);auditShape(p,L,D,b);
  let A=matrix(p,L,D,b),V=inverse(A);
  let rec={block:b,dimension:A.length,entries:A.length*A.length,normalization:true,coverage:true,product:true};
  if(stage){let generated=emit(p,b,L,D,A,V);rec.target=generated.root+"Unit";plans.push(generated)}
  result.blocks.push(rec);console.log("BLOCK_EXACT",JSON.stringify(rec));
 }
 if(stage){
   let files=Object.assign({},...plans.map(x=>x.files)),bytes=Object.values(files).reduce((s,v)=>s+Buffer.byteLength(v),0);
   if(bytes>256*1024*1024)throw Error("generated sources exceed bounded staging budget");
   for(let [m,s] of Object.entries(files)){let f=path.join(repo,m.replaceAll(".","/")+".lean");if(fs.existsSync(f))throw Error("refusing to overwrite "+f)}
   for(let [m,s] of Object.entries(files)){let f=path.join(repo,m.replaceAll(".","/")+".lean");fs.writeFileSync(f,s,{flag:"wx"});result.files[m]=sha(s)}
 }
 const out=at("--manifest");
 if(out)fs.writeFileSync(out,JSON.stringify(result,null,2)+"\n",{flag:"wx"});
 console.log("EXTERNAL_ONLY",JSON.stringify({blocks:result.blocks.length,entries:result.blocks.reduce((s,x)=>s+x.entries,0)}));
}
export {range,parsePlan,deriveBlock,auditShape,matrix,pack};
import {pathToFileURL} from "node:url";
if (process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) main();
