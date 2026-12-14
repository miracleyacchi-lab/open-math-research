// Pure exact integer regression (safe integer range in loops).
const ceil=(n,d)=>Math.ceil(n/d), floor=(n,d)=>Math.floor(n/d);
function params(a,m){let r=ceil(a*m*m,a+2*m-2),q=floor(r,a),k=r%a,h=m-2*q,p=a-2*h-2;return {a,m,r,q,k,h,p}}
function criterion({a,h,q,k,p}){
 if(h<2||p<0||q<1||k<0||k>=a)return null;
 if(k===0)return q*p>=h*h?'single':null;
 if(k-1>(h-1)**2)return null;
 let u=a-k,x=h*h-k-2*(h-1),y=h*h-k,C1=2*(p+2),C2=2*(p+4);
 if(k<=u&&a-2>=C1){let t=ceil(x,C1);if(t<=q&&y<=p*q-p*ceil(t*k,u)+(C1-p)*floor((q-t)*k,u))return 'A'}
 let b1=Math.min(k,u-a%2),b2=(k-b1)/2,s0=u-b1;
 if((b1&&a-2<C1)||(b2&&a-2<C2))return null;
 let M=k*ceil(Math.max(0,x-C2*floor(q*b2,k)),C1);
 return M<=q*b1&&y<=p*floor(q*s0,u)+C1*floor(q*b1-M,u)?'B':null;
}
let tested=0,success=0,methods={A:0,B:0,single:0};
for(let a=9;a<=101;a+=2)for(let m=a;m<=floor(a*a,2);m++){
 let v=params(a,m),{r,q,k,h,p}=v,delta=r*(a+2*m-2)-a*m*m,t=criterion(v);tested++;
 if(p>=0&&h>=2&&q*(a*p+4*k)-(a*h*h-k*(a+2*h-2))!==delta)throw Error('slack');
 if(t){success++;methods[t]++}
 if(p>=1&&k>=1&&k<=floor(a,2)&&h>=2&&k-1<=(h-1)**2&&a-2>=2*(p+2)&&delta>=2*(p+2)*a&&!t)throw Error('sufficiency');
}
if(tested!==85822||success!==38850||methods.A!==31473||methods.B!==4245||methods.single!==3132)throw Error('independent counts');
console.log({tested,success,methods});
