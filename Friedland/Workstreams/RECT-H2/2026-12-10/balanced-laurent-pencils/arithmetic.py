from collections import Counter
from gate import params,gate
import sys
from pathlib import Path
import argparse

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--prior',type=Path,default=Path(__file__).resolve().parent.parent/'shift-cokernel-transfer')
    ap.add_argument('--twoend',type=Path,default=Path(__file__).resolve().parent.parent/'two-ended-laurent-transfer')
    args=ap.parse_args();sys.path.extend([str(args.prior),str(args.twoend)])
    from check import gate as shift
    from transfer import gate as trans
    from twoend_gate import gate as end
    import importlib.util
    spec=importlib.util.spec_from_file_location('prior_arithmetic',args.prior/'arithmetic.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    C=Counter();add=[];pf=[];other=[]
    for b in range(5,301):
        for c in range(b+1,2*b-2):
            r,*_=params(b,c);s=shift(b,c);t=trans(b,c);e=end(b,c);g=gate(b,c)
            old=bool(m.previous(b,c)[0] or s and s[1] or t and t[0] or e and e[0]);new=old or bool(g and g[0]);perfect=r*(b+c+1)==3*b*c
            if g and e:assert g[1][-1]>=e[1][-1],(b,c,g,e)
            C.update(total=1,old=old,new=new,additional=new and not old,perfect=perfect,perfect_old=perfect and old,perfect_new=perfect and new)
            if new and not old:
                add.append((b,c,r,g[1]));C['floor_'+str(g[1][0])]+=1
                if perfect:pf.append(add[-1])
            elif not new and g and len(other)<10:other.append((b,c,r,g[1]))
    print('comparison',dict(C));print('examples',add[:25]);print('perfect additions',pf);print('remaining equal-floor examples',other)
if __name__=='__main__':main()
