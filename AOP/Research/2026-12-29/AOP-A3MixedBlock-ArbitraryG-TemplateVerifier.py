# Place AOP-A3MixedBlock-TemplateVerifier.py next to this file and use importlib
# (hyphenated archive filename). Same deterministic run(...) exact mod1009.
import importlib.util, pathlib
p=pathlib.Path(__file__).with_name("AOP-A3MixedBlock-TemplateVerifier.py")
s=importlib.util.spec_from_file_location("a3_template_run",p)
m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
seed=20261230
def check(A,B,C,g,hA,hB,hC):
    global seed
    args=(A,B,C,g,hA,hB,hC,seed)
    n,R=m.run(*args);print(args,n,R,flush=True);seed+=1
    assert n==R,args
check(3,3,3,0,6,3,0)
for g in (12,13,14):
    for u in range(3):
        for v in range(3):
            b,c=g+u,g+v
            check(3,b,c,g,(3*b*c-g*(b+c+1))//3,0,0)
for g in (12,13,14):
    for u in range(3):
        b=g+u
        check(3,b,3,0,2*b-g,3,g)
        check(3,b,3,0,3*b-g,0,g)
print("PASS 46")
