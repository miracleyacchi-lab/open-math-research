// Reproduce with node audit.mjs
function audit(){
  const counts={syntheticForests:0,thresholdCuts:0,arbitraryCuts:0,congruences:0,normChecks:0,negativePathChecks:0,degenerateForests:0,degenerateShapeChecks:0,linearCoefficientChecks:0,firstOrderChecks:0,linearMassChecks:0,coefficientSignChecks:0,sourceSideCases:0,sourceSideCuts:0,orderStatisticChecks:0};
  const ck=(x,m)=>{if(!x)throw Error(m)};
  const pow2=n=>2n**BigInt(n),abs=x=>x<0n?-x:x;
  let state=1052;function rnd(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n}
  function make(nodes,h,w,ch){
    let p=pow2(h)*5n**BigInt(w)*ch.reduce((z,j)=>z*nodes[j].p,1n)-1n;
    ck(p>=3n&&p%2n===1n,"positive odd label");
    nodes.push({h,w,ch,p});return nodes.length-1;
  }
  function check(nodes,roots,T,explicit=null,source=null){
    let vis=[],cuts=[],hidden=[],z=new Map(),parent=new Map(),subcost=new Map(),depth=new Map();
    for(let i=0;i<nodes.length;i++)for(let j of nodes[i].ch){ck(!parent.has(j),"unique parent");parent.set(j,i)}
    for(let i=0;i<nodes.length;i++){let v=nodes[i];subcost.set(i,pow2(v.h)*5n**BigInt(v.w)*v.ch.reduce((x,j)=>x*subcost.get(j),1n))}
    const iscut=i=>explicit?explicit.has(i):nodes[i].h>=T;
    function hide(i){hidden.push(i);for(let j of nodes[i].ch)hide(j)}
    function visit(i,d){
      const v=nodes[i];depth.set(i,d);
      if(iscut(i)){ck(v.h>=T,"cut threshold");cuts.push(i);hide(i);z.set(i,-1n);return -1n}
      vis.push(i);let a=pow2(v.h)*5n**BigInt(v.w)*v.ch.reduce((a,j)=>a*visit(j,d+1),1n)-1n;
      ck(a!==0n&&abs(a)%2n===1n,"nonzero odd evaluation");z.set(i,a);return a;
    }
    let R=roots.reduce((a,i)=>a*visit(i,0),1n),P=roots.reduce((a,i)=>a*nodes[i].p,1n),M=pow2(T);
    ck(vis.length+hidden.length===nodes.length&&new Set([...vis,...hidden]).size===nodes.length,"partition");
    ck((P-R)%M===0n,"root congruence");
    for(let i of [...vis,...cuts]){ck((nodes[i].p-z.get(i))%M===0n,"node congruence");counts.congruences++}
    let hv=vis.reduce((n,i)=>n+nodes[i].h,0),wv=vis.reduce((n,i)=>n+nodes[i].w,0),c=cuts.length,Uv=pow2(hv)*5n**BigInt(wv);
    ck(abs(R)<=Uv*pow2(c),"cut norm bound");counts.normChecks++;
    let anum=1n,aden=1n,negChild=new Map(),used=new Set();
    for(let i of vis){
      const v=nodes[i],a=abs(z.get(i));let den=pow2(v.h)*5n**BigInt(v.w)*v.ch.reduce((a,j)=>a*abs(z.get(j)),1n);
      anum*=a;aden*=den;
      if(z.get(i)<0n){
        let j=v.ch.find(j=>z.get(j)<0n);
        ck(j!==undefined&&!used.has(j),"negative child");negChild.set(i,j);used.add(j);
        ck(a>=2n*abs(z.get(j))+1n,"negative path growth");
      }else ck(a<den,"positive correction");
    }
    ck(abs(R)*aden===Uv*anum,"absolute product identity");
    let covered=new Set(),paths=0;
    for(let i of vis)if(z.get(i)<0n&&!used.has(i)){
      let n=1n,d=1n,j=i;
      while(negChild.has(j)){
        ck(!covered.has(j),"disjoint negative path");covered.add(j);let a=abs(z.get(j));n*=a;d*=a-1n;j=negChild.get(j);
      }
      ck(cuts.includes(j)&&z.get(j)===-1n,"negative path starts at cut");
      ck(n<2n*d,"negative path factor <2");paths++;counts.negativePathChecks++;
    }
    ck(paths<=c&&covered.size===negChild.size,"negative path coverage");
    if(roots.length>0&&R===1n&&roots.every(i=>!cuts.includes(i))){
      counts.degenerateForests++;
      let term=0;
      for(let i of vis){
        const v=nodes[i];ck(v.h===1&&v.w===0&&z.get(i)===1n,"degenerate visible shape");
        const cc=v.ch.filter(j=>cuts.includes(j)).length,vc=v.ch.length-cc;
        ck(cc%2===0,"even cut children");
        if(vc===0){ck(cc>=2,"terminal has two cut children");term++}
        counts.degenerateShapeChecks++;
      }
      ck(c%2===0&&c>=2*roots.length&&term>=roots.length,"degenerate cut count");
      if(c===2*roots.length){ck(term===roots.length&&vis.every(i=>nodes[i].ch.filter(j=>vis.includes(j)).length<=1),"minimal degeneracy unary");}
      const S1=cuts.reduce((a,i)=>a+pow2(depth.get(i))*(nodes[i].p+1n),0n);
      ck(c>0&&S1>0n&&(P-1n+S1)%pow2(2*T)===0n,"first-order expansion");counts.firstOrderChecks++;
      const U=nodes.reduce((a,v)=>a*pow2(v.h)*5n**BigInt(v.w),1n);
      ck(S1*pow2((c-1)*T)<=BigInt(c)*U,"linear mass");counts.linearMassChecks++;
      function evalvars(i,which){
        if(cuts.includes(i))return i===which?0n:-1n;
        return 2n*nodes[i].ch.reduce((a,j)=>a*evalvars(j,which),1n)-1n;
      }
      for(let i of cuts){
        let value=roots.reduce((a,j)=>a*evalvars(j,i),1n);
        ck(value-1n===-pow2(depth.get(i)),"linear coefficient");counts.linearCoefficientChecks++;
      }
      if(c<=10){
        const idx=new Map(cuts.map((j,k)=>[j,k]));
        function times(a,b){let out=new Map();for(let [i,v]of a)for(let[j,w]of b){ck(!(i&j),"disjoint variables");out.set(i|j,(out.get(i|j)||0n)+v*w)}return out}
        function poly(i){if(idx.has(i))return new Map([[0,-1n],[1<<idx.get(i),1n]]);
          let a=nodes[i].ch.reduce((a,j)=>times(a,poly(j)),new Map([[0,2n]]));
          a.set(0,(a.get(0)||0n)-1n);return a;}
        let a=roots.reduce((a,j)=>times(a,poly(j)),new Map([[0,1n]]));
        ck(a.get(0)===1n,"polynomial constant");
        for(let [i,v]of a){let b=i.toString(2).replace(/0/g,"").length;ck(b%2?v<0n:v>0n,"alternating coefficients");counts.coefficientSignChecks++}
        let x=cuts.map(i=>nodes[i].p+1n),p=0n;for(let [i,v]of a){let t=v;for(let j=0;j<c;j++)if(i>>j&1)t*=x[j];p+=t}ck(p===P,"polynomial actual value");
      }
    }
    if(source){
      const {s,c0}=source;let S=BigInt(c0)*P;
      ck((S-1n)%M===0n&&BigInt(c0)*nodes.reduce((a,v)=>a*pow2(v.h)*5n**BigInt(v.w),1n)<pow2(s+1),"signed side hypotheses");
      if(BigInt(c0)*R!==1n){
        ck(M-1n<=BigInt(c0)*abs(R),"integer gap");
        const highs=nodes.filter(v=>v.h>=T);
        ck(T+highs.reduce((a,v)=>a+v.h-1,0)<=s+1,"order statistic inequality");
      }
      counts.sourceSideCuts++;
    }
  }
  for(let r=0;r<600;r++){
    let n=1+rnd(24),ch=Array.from({length:n},()=>[]),roots=[];
    for(let i=0;i<n;i++){if(i===n-1||rnd(5)===0)roots.push(i);else ch[i+1+rnd(n-i-1)].push(i)}
    let nodes=[];for(let i=0;i<n;i++){let h=1+rnd(14),w=rnd(3);if(!ch[i].length&&h===1&&w===0)h=2;make(nodes,h,w,ch[i])}
    for(let T=2;T<=15;T++){check(nodes,roots,T);counts.thresholdCuts++}
    let T=2+rnd(8),sel=new Set();
    function choose(i){if(nodes[i].h>=T&&rnd(2)===0)sel.add(i);else nodes[i].ch.forEach(choose)}
    roots.forEach(choose);check(nodes,roots,T,sel);counts.arbitraryCuts++;counts.syntheticForests++;
  }
  for(let r=0;r<250;r++){
    const nodes=[],roots=[],T=2+rnd(10),nr=1+rnd(3);
    function cut(){let ch=[];if(rnd(3)===0)ch.push(make(nodes,2+rnd(8),rnd(2),[]));return make(nodes,T+rnd(8),rnd(3),ch)}
    for(let j=0;j<nr;j++){
      let k=2+2*rnd(3),cs=Array.from({length:k},cut);
      let p=make(nodes,1,0,cs);
      if(rnd(2)===0){let q=make(nodes,1,0,[cut(),cut()]);p=make(nodes,1,0,[p,q])}
      for(let l=rnd(4);l>0;l--)p=make(nodes,1,0,[p]);
      roots.push(p);
    }
    check(nodes,roots,T);counts.thresholdCuts++;counts.syntheticForests++;
  }
  function factor(x){let a=[];for(let p=2n;p*p<=x;p+=(p===2n?1n:2n)){if(x%p)continue;let k=0;while(x%p===0n){x/=p;k++}a.push([p,k])}if(x>1n)a.push([x,1]);return a}
  function closure(Q){
    let nodes=[],seen=new Set();
    function rec(p){
      if(p<=5n||p%3n!==1n||seen.has(String(p)))throw Error("reject");
      seen.add(String(p));let h=0,w=0,ch=[];
      for(let [q,k]of factor(p+1n)){if(q===2n)h=k;else if(q===5n)w=k;else{if(k!==1)throw Error("reject");ch.push(rec(q))}}
      let i=make(nodes,h,w,ch);ck(nodes[i].p===p,"actual factorization");return i;
    }
    try{let roots=[];for(let [p,k]of factor(Q)){if(k!==1)return null;roots.push(rec(p))}
      return {nodes,roots}
    }catch(e){if(e.message==="reject")return null;throw e}
  }
  for(let s=3;s<=35;s+=2){
    if(s%5===0)continue;let chi=s%8===1||s%8===7?1n:-1n;
    for(let [c0,sg] of [[1,-chi],[5,chi]]){
      let A=pow2(s)+sg*pow2((s+1)/2)+1n;ck(A%BigInt(c0)===0n,"signed integer");
      let v=closure(A/BigInt(c0));if(!v)continue;
      let {nodes,roots}=v;
      let num=nodes.reduce((a,v)=>a*(v.p+1n),1n),den=nodes.reduce((a,v)=>a*v.p,1n);
      if(2n*num>=3n*den||BigInt(c0)*nodes.reduce((a,v)=>a*pow2(v.h)*5n**BigInt(v.w),1n)>=pow2(s+1))continue;
      counts.sourceSideCases++;for(let T=2;T<=(s+1)/2;T++)check(nodes,roots,T,null,{s,c0});
    }
  }
  for(let s=41;s<=1201;s+=2)for(let k=2;k<=Math.min(30,s);k++){
    for(let T=Math.max(2,Math.floor(s/(k+1))-2);T<=Math.min((s+1)/2,Math.floor(s/(k+1))+4);T++){
      if(T+k*(T-1)<=s+1)ck(T<=1+Math.floor(s/(k+1)),"nondegenerate kth");
      for(let c=k;c<=Math.min(k+5,Math.floor((s+1)/T));c++)if(pow2((c+1)*T)<BigInt(c)*pow2(s+1))ck(T<=1+Math.floor(s/(k+1)),"degenerate kth");
      counts.orderStatisticChecks++;
    }
  }
  return {status:"CUT_IDENTITIES_EXACT_CHECKS_PASSED",counts,scope:"Synthetic odd-integer forests, deliberately constructed degeneracies, and locally admissible small signed sources only. No new exact H2 solution; tests are not the universal proof."}
}
console.log(JSON.stringify(audit(),null,2));
