from check import *
tests=[(9,12,13,4),(9,13,14,4),(9,18,21,4),(11,17,18,5),(11,20,22,5),(13,26,28,6),(13,40,45,6)]
for i,(a,b,c,t) in enumerate(tests):
    ts,ss,u,q,br=plan(a,b,c,t)
    print('routing',a,b,c,t,'u',u,'q',q,'shared',sum(br)//2,flush=True)
    for attempt in range(3):
        seed=2500+3*i+attempt
        try:
            literal(a,b,c,ts,ss,seed,actual=i in (0,1))
            break
        except AssertionError as e:
            print('rejected finite-field sample',seed,str(e),flush=True)
    else:raise RuntimeError('all retries failed')
