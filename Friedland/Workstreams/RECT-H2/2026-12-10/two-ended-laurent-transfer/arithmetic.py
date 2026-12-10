"""Reproduce only the stated prior sufficient-gate comparison and family checks."""
from collections import Counter
from pathlib import Path
import argparse
import sys
from twoend_gate import params,gate

def main():
 ap=argparse.ArgumentParser()
 ap.add_argument('--prior',type=Path,default=Path(__file__).resolve().parent.parent/'shift-cokernel-transfer')
 args=ap.parse_args()
 sys.path.insert(0,str(args.prior.resolve()))
 from check import gate as prior_shift
 from transfer import gate as prior_transfer
 # Avoid shadowing this file's name with the prior arithmetic module.
 import importlib.util
 spec=importlib.util.spec_from_file_location('prior_arithmetic',args.prior/'arithmetic.py')
 mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
 C=Counter();perfect=[]
 for b in range(5,301):
  for c in range(b+1,2*b-2):
   r,*_=params(b,c);g=gate(b,c);s=prior_shift(b,c);t=prior_transfer(b,c)
   old=bool(mod.previous(b,c)[0] or (s and s[1]) or (t and t[0]));new=old or bool(g and g[0]);pf=r*(b+c+1)==3*b*c
   C.update(total=1,prior=old,after=new,added=new and not old,perfect=pf,perfect_prior=pf and old,perfect_after=pf and new)
   if new and not old:
    C['floor_'+str(g[1][0])]+=1
    if pf:perfect.append((b,c,r))
 print('comparison',dict(C));print('perfect additions',perfect)
 n=0
 for d in range(1,101):
  for m in range(1,101):
   h=(3*d+2)*m+3*d+1;b=(6*d+5)*h;c=3*(d+1)*((6*d+5)*m+6*d+3);r=9*(d+1)*h
   j=3*(d+1)*m;J=3*(d+1)*(2*m+3)
   assert 5<=b<c<2*(b-1) and r*(b+c+1)==3*b*c and params(b,c)[0]==r
   ok,info=gate(b,c);assert ok and info==(d,h,2*h,j,J,h*J,2*h*j,h*j,2*h*j) and h*J-h*j>r
   n+=1
 print('family controls',n)
if __name__=='__main__':main()
