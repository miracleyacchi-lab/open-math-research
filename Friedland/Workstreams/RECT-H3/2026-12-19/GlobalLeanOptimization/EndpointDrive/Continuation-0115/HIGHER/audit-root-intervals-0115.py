#!/usr/bin/env python3
"""Exact arithmetic bounds for the scheduling census, not Lean verification."""
from collections import Counter
from pathlib import Path
d={'__name__':'pinned'}
p=Path(__file__).resolve().parent
exec(compile((p/'higher-pinned.py').read_bytes(),'higher-pinned.py','exec'),d)
out=Counter()
for a,b,E,lo,hi in d['formats'](65,350):
    if b==65:
        out['width65_fixed']+=1
        continue
    L=a+b-2
    # Keep first axes separate; route only the PaperRows.smallDeficit input.
    if a<=12:
        out['firstAxes_only']+=1
        continue
    x=max(lo,L+5)
    if x>hi:
        out['early_only']+=1
        continue
    out['smallDeficit_late_intervals']+=1
    out['smallDeficit_late_c_values']+=hi-x+1
    if 4*a<=b:
        # Actual critical interval numerator. Cross multiplication is strict.
        assert (a*b-E-1)*L < x*(E+1)
        out['narrow_first_k5_intervals']+=1
        out['narrow_first_k5_c_values']+=hi-x+1
    elif b>=130 and 4*E>=5*L:
        out['potential_k7_extension_intervals']+=1
    else:
        out['other_intervals']+=1
for k,v in out.items():
    print(f'{k}\t{v}')
print('Routing split only; no hypothetical geometric coverage subtracted.')
