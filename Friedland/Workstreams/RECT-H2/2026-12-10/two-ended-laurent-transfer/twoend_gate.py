from collections import Counter

def params(b,c):
 r=(3*b*c+b+c)//(b+c+1);p=r-b;q=r-c;u=2*b-r;v=2*c-r;k=p-u;l=v-q
 return r,p,q,u,v,k,l

def gate(b,c):
 r,p,q,u,v,k,l=params(b,c)
 if min(k,l)<=0:return None
 d,h=divmod(u,k);e,j=divmod(q,l)
 if d!=e or d<1:return None
 H=k-h;J=l-j;K=h*J;C=H*j
 m=min(j,J)
 old=min(h,H)*m
 if h<=H:
  D=min(h,H-h);R=h*m+D*(min(2*j,J)-m)
 else:
  D=min(H,h-H);R=H*m+D*(min(j,2*J)-m)
 assert old<=R<=min(K,C)
 return K-R<=r,(d,h,H,j,J,K,C,old,R)
