// Run node extra_audit.mjs
function audit(){
 const D=2n**18n,A=D-1n,counts={abundanceProductChecks:0,evenOddChargeControls:0,evenMinPrimeCounts:0};
 function ck(v,s){if(!v)throw Error(s)}
 ck(2n*25n*A*A>3n*16n*D*D,"two even W2 packets");counts.abundanceProductChecks++;
 ck(2n*3125n*A*A>3n*2048n*D*D,"one even W2 one odd W3");counts.abundanceProductChecks++;
 ck(2n*625n**3n*A**3n>3n*512n**3n*D**3n,"three odd W3");counts.abundanceProductChecks++;
 for(let r=1;r<=8;r++){
   let O=2**(r-1),E=O-1;
   for(let m=0;m<2**r;m++){
     let e3=0;
     for(let i=0;i<r-1;i++)if(m>>i&1)e3+=2**(r-i-2);
     let actual=0;
     for(let d=1;d<2**r;d++){
       const bits=d.toString(2).replace(/0/g,"").length;
       if(bits%2===0 && ((d&-d)&m)!==0)actual++;
     }
     ck(actual===e3,"even min count");counts.evenMinPrimeCounts++;
     for(let n3=0;n3<=Math.min(2,O);n3++)for(let n2=0;n2<=Math.min(1,e3);n2++){
       if(n2&&n3)continue;
       const cost=6*O-3*n3+E+4*e3-3*n2;
       ck(cost>=3*O+3*Math.max(O-2,0)+E+4*e3,"combined lower bound");counts.evenOddChargeControls++;
     }
   }
 }
 return {status:"EXACT_PRODUCT_COUNT_CHECKS_PASSED",counts};
}
console.log(JSON.stringify(audit(),null,2));
