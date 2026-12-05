"""Independent integer-only audit of the gap, same domain as audit.py."""
import json
out={k:0 for k in ['arithmetic_cases','admissible_marked_cases','gap_large_m','gap_pure_small_m','gap_small_N','gap_small_m_large_N','pure_layer_residue_checks','pure_first_bound_checks']}
for b,g in ((2,5),(5,2)):
    for K in range(1,6):
        j=3*K+1 if b==2 else K+1
        C=4*b**(2*j)
        for m in range(1,46):
            bm=b**m
            for q in (3,5,7,11,13,17,19,23,29):
                N=m*q; D=N-m; bN=b**N
                for w in range(K+1):
                    U=g**w*(bm+1)*bN
                    for z in range(min(j,D)+1):
                        out['arithmetic_cases']+=1
                        A=U; B=b**(z+m)*(bN+1)
                        if not (B<A<2*B and (w or m<=j)): continue
                        assert (A-B)*C>=B
                        out['admissible_marked_cases']+=1
                        if w==0: out['gap_pure_small_m']+=1
                        elif m>j: out['gap_large_m']+=1
                        elif N>=m+j+1: out['gap_small_m_large_N']+=1
                        else: out['gap_small_N']+=1
for k in range(3,65):
    for q in (3,5,7,11,13,17,19,23,29,31,37,41,43):
        m=pow(2,k,30); prev=True
        for i in range(45):
            flag=m%3==2 or m%5==4 or m%10==6
            assert (i!=0 or flag) and (prev or flag)
            prev=flag; m=m*q%30
            out['pure_layer_residue_checks']+=1
for q in (3,5,7,11,13,17,19,23,29,31,37,41,43):
    for m in (1,2):
        assert 13*(2**m+1)*2**(m*q)>=16*(2**(m*q)+1)*2**m
        out['pure_first_bound_checks']+=1
assert 16**4>2*13**4
print(json.dumps(out,sort_keys=True,indent=2))
