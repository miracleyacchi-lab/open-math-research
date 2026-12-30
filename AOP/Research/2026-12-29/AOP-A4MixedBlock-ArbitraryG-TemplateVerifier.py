# Load prior deterministic modular verifier, same exact arithmetic.
import importlib.util, pathlib
p=pathlib.Path(__file__).with_name("AOP-A3MixedBlock-TemplateVerifier.py")
s=importlib.util.spec_from_file_location("base_template_run",p)
m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
seed=4012026
def check(A,B,C,g,hA,hB,hC):
    global seed
    args=(A,B,C,g,hA,hB,hC,seed)
    n,R=m.run(*args);print(args,n,R,flush=True);seed+=1
    assert n==R,args
check(4,4,4,4,6,0,0)
check(4,4,4,0,8,4,4)
check(4,4,4,0,12,4,0)
for g in (4,5,6,7):
    for u in range(4):
        for v in range(4):
            b,c=g+u,g+v
            check(4,b,c,g,(4*b*c-g*(b+c+2))//4,0,0)
for g in (4,5,6,7):
    for u in range(4):
        b=g+u
        check(4,b,4,0,3*b-g,4,g)
        check(4,b,4,0,4*b-g,0,g)
print("PASS 99")
