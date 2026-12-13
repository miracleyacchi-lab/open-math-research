// Retained normalized witnesses only. No seed search, no proof bypass.
// Generate into a NEW directory. The caller must audit the exact changed
// source and run the strict build, leanchecker and axiom allowlist before
// making any verification claim. Never change the active checkout here.
import fs from "node:fs";
import path from "node:path";
import {pathToFileURL} from "node:url";
import * as normal from "./generate_square_h2_reduced.mjs";
import {render} from "./convert_square_h2_literal_active.mjs";

function buildCompactCase(source,name,normal,render) {
  if (!/^EvenSeeded(?:12|14)_\d+$/.test(name)) throw Error("unsupported retained frontier");
  const p=normal.parsePlan(source), {a,m,r,ks}=p, nb=a/2;
  if(name!==`EvenSeeded${a}_${m}` || p.swaps.length!==nb || m>71)
    throw Error("this converter is for the measured medium-width generator-heavy frontier");
  const range=n=>Array.from({length:n},(_,i)=>i);
  const arr=xs=>"#["+Array.from(xs).join(",")+"]";
  const P="ResearchVerification/Friedland/SquareH2/";
  const N="ResearchVerification.Friedland.SquareH2.";
  const mod=x=>(x%1009+1009)%1009;
  const inv=new Uint16Array(1009);inv[1]=1;
  for(let i=2;i<1009;i++)inv[i]=mod(-Math.floor(1009/i)*inv[1009%i]);
  const exactPivots=A=>{
    const B=A.map(v=>Uint16Array.from(v)),n=B.length;
    if(!n||B.some(row=>row.length!==n))throw Error("non-square minor");
    let product=1;
    for(let i=0;i<n;i++){
      let k=i;while(k<n&&!B[k][i])k++;
      if(k===n)throw Error("retained minor singular: "+i+"/"+n);
      [B[i],B[k]]=[B[k],B[i]];
      let v=B[i][i];product=product*v%1009;
      for(let j=i;j<n;j++)B[i][j]=B[i][j]*inv[v]%1009;
      for(let k=i+1;k<n;k++){
        const v=B[k][i];if(v)for(let j=i;j<n;j++)B[k][j]=mod(B[k][j]-v*B[i][j]);
      }
    }
    return product;
  };
  const pack=row=>{let n=0n;for(let j=row.length-1;j>=0;j--)n=n*1009n+BigInt(row[j]);return n.toString()};
  const unpack=(n,row)=>{
    let v=BigInt(n);for(let j=0;j<row.length;j++){if(v%1009n!==BigInt(row[j]))throw Error("factor digit mismatch");v/=1009n}
    if(v!==0n)throw Error("factor overflow");
  };
  let L,blocks=[];
  for(let b=0;b<nb;b++){
    const result=normal.deriveBlock(p,b);L=result.L;
    const D=result.D;normal.auditShape(p,L,D,b);
    const A=normal.matrix(p,L,D,b),n=A.length,product=exactPivots(A);
    const {rx,sx,own,coords,columns,yy,zz}=D;
    const yc=range(r).map(t=>pack(yy.slice(t*m,(t+1)*m)));
    const zc=range(r).map(t=>pack(zz.slice(t*m,(t+1)*m)));
    for(let t=0;t<r;t++){unpack(yc[t],yy.slice(t*m,(t+1)*m));unpack(zc[t],zz.slice(t*m,(t+1)*m))}
    const slopes=range(m).map(j=>{let t=own[j]??0,g=L.groups[t];return L.owners[t]===b?rx[2*g+1]:L.owners[t]===b+1?L.scales[t]*sx[2*g+1]:0});
    const rev=Array(2*m*m).fill(0);coords.forEach((q,j)=>rev[q]=j);
    for(let j=0;j<own.length;j++)if(BigInt(yc[own[j]])!==1009n**BigInt(j)||yc[own[j]]!==zc[own[j]])throw Error("own row mismatch");
    blocks.push({b,k:own.length,n,rx,sx,own,coords,selected:columns,rev,yc,zc,slopes,product});
  }
  const out=render(p,name,L,blocks);
  const full=N+name;
  for(const f of out.files){
    if(f.path===P+name+"CompactLayout.lean"){
      const at=f.content.indexOf("\nset_option maxRecDepth");
      if(at<0)throw Error("layout template changed");
      f.content=f.content.slice(0,at)+"\nend "+full+"\n";
      continue;
    }
    if(!f.content.includes("(layout plan)"))throw Error("retained template changed: "+f.path);
    f.content=f.content.replaceAll("(layout plan)","compactLayout").replaceAll("  rw [layout_eq]\n","");
    const match=f.path.match(/Shape(\d+)\.lean$/);
    if(match){
      const b=Number(match[1]),D=blocks[b],{k}=D;
      const stripes=range(m).map(j=>D.coords.filter(q=>Math.floor(q/m)%m===j));
      if(JSON.stringify(stripes.flat())!==JSON.stringify(D.coords))throw Error("coordinate order mismatch");
      const start=f.content.indexOf("private def reverse"+b+" ");
      const end=f.content.indexOf("#print axioms normalized"+b,start);
      if(start<0||end<0)throw Error("coverage template changed");
      const replacement=`private def stripeLiteral${b} : Fin ${m} → List ℕ := fun j =>
  (${arr(stripes.map(v=>"["+v.join(",")+"]"))} : Array (List ℕ))[j.val]?.getD []

${range(m).map(j=>`set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stripe${b}_${j} : stripeLiteral${b} ${j} = ReducedCoverStripes.stripe ${m} ${k} slopes${b} ${j} := by
  decide +kernel`).join("\n\n")}

private theorem stripes_eq${b} : stripeLiteral${b} = ReducedCoverStripes.stripe ${m} ${k} slopes${b} := by
  funext j
  fin_cases j
${range(m).map(j=>`  · exact stripe${b}_${j}`).join("\n")}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers${b} : covers (r:=${r}) (m:=${m}) compactLayout reduced${b} ${b} (by decide) (by decide) := by
  apply (covers_iff compactLayout shapeData${b} ${b} (by decide) (by decide) Y${b} Z${b}).mpr
  apply ReducedCoverStripes.covers_of_codes compactLayout shapeData${b} ${b} (by decide) (by decide)
  rw [slopes_eq${b},ReducedCoverStripes.active_codes_stripes]
  change (List.ofFn stripeLiteral${b}).flatten = (List.ofFn (ReducedCoverStripes.stripe ${m} ${k} slopes${b})).flatten
  rw [stripes_eq${b}]

`;
      f.content=(f.content.slice(0,start)+replacement+f.content.slice(end))
        .replace("import "+N+"ReducedCoverInverse","import "+N+"ReducedCoverStripes")
        .replace("def shapeData"+b+" :","set_option maxRecDepth 100000 in\ndef shapeData"+b+" :");
    }
  }
  return {files:out.files,imports:[`import ${full}CompactLayout`],
    audit:blocks.map(d=>({block:d.b,dimension:d.n,nonzero_pivot_product_mod_1009:d.product,own:true,coverage:true,packed_roundtrip:true,retained_swaps:true}))};
}
export {buildCompactCase};
if(process.argv[1] && import.meta.url===pathToFileURL(path.resolve(process.argv[1])).href){
  const [name,dest,...rest]=process.argv.slice(2);
  if(rest.length||!name||!dest||fs.existsSync(dest))throw Error("usage: node scripts/compact_square_h2_retained_frontier.mjs CASE NEW_DIRECTORY");
  const source=fs.readFileSync("ResearchVerification/Friedland/SquareH2/"+name+"Input.lean","utf8");
  const result=buildCompactCase(source,name,normal,render);
  const bytes=result.files.map(f=>Buffer.byteLength(f.content));
  if(bytes.some(n=>n>512*1024)||bytes.reduce((s,n)=>s+n,0)>2*1024*1024)throw Error("candidate source capacity");
  for(const f of result.files){const target=path.join(dest,f.path);fs.mkdirSync(path.dirname(target),{recursive:true});fs.writeFileSync(target,f.content,{flag:"wx"})}
  fs.writeFileSync(path.join(dest,"imports.txt"),result.imports.join("\n")+"\n",{flag:"wx"});
  fs.writeFileSync(path.join(dest,"audit.json"),JSON.stringify({status:"external_arithmetic_only",audit:result.audit},null,2)+"\n",{flag:"wx"});
  console.log(JSON.stringify({case:name,status:"external_arithmetic_only",audit:result.audit}));
}
