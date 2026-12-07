#!/usr/bin/env python3
from pathlib import Path
import json
H=Path(__file__).resolve().parent
a=13
def r(m):return (a*m*m+a+2*m-3)//(a+2*m-2)
A=[13,14,15,16,17,18,19,20,23,24,27,30,33,36,41,48,55,66,83,108,153,258,781]
assert A==[m for m in range(13,782) if m<15 or r(m)<r(m-2)+13]
for m in range(13,784):
    rr=r(m);den=2*m+11
    assert (rr-1)*den<13*m*m<=rr*den
    if m not in A:assert rr==r(m-2)+13
    if m%2==0 and m>=258:assert 1573<=3*den and rr-13*(m//2)==-35
    if m%2 and m>=781:assert 1573<=den and rr-13*(m//2)==-29
    # Exact rational decomposition, using denominator 4(2m+11).
    assert (26*m-143)*den+1573==52*m*m
for m,q in [(16,6),(55,25)]:
    assert 13*q==r(m) and q*(13+2*m-2)>=m*m
assert 13*781*781==5041*(2*781+11)
assert r(258)==1642 and 1642*527-13*258*258==2
out=dict(a=a,anchors=[dict(m=m,r=r(m)) for m in A],
         last_even=258,last_odd=781,tail_even=-35,tail_odd=-29,
         infinity_justification='1573<=3(2m+11) for even m>=258;1573<=2m+11 for odd m>=781; denominators increase')
(H/'anchor_results.json').write_text(json.dumps(out,indent=2)+'\n')
print('ALL_A13_ANCHOR_ARITHMETIC_PASS',len(A),'finite_widths',771,'exact_permanent_tails',258,781)
