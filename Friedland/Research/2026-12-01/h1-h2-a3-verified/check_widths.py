#!/usr/bin/env python3
"""Arithmetic verification of exact seven-slice width coverage."""
from math import ceil

def r(m):return (7*m*m+2*m+4)//(2*m+5)

s=(7,8,9)
for m in range(7,10001):
    if m in (7,8):
      target=19 if m==7 else 22
    elif m%2:
      if m<15:target=25+7*((m-9)//2)
      elif m<85:target=45+7*((m-15)//2)
      else:target=289+7*((m-85)//2)
    elif m<28:
      target=28+7*((m-10)//2)
    else:target=90+7*((m-28)//2)
    assert target==r(m),(m,target,r(m))
print('SEVEN_WIDTH_CEIL_FORMULAS_VERIFIED_INTEGERS_7_THROUGH_10000')

# Symbolic inequalities that prove the formulas for unbounded tails:
# m even >= 28, q=(7m-16)/2:
# q*(2m+5)-7m^2 = (3m-80)/2 >= 0,
# (q-1)*(2m+5)-7m^2 = (-m-90)/2 < 0.
# m odd >= 85, q=(7m-17)/2:
# q*(2m+5)-7m^2 = (m-85)/2 >= 0,
# (q-1)*(2m+5)-7m^2 = (-3m-95)/2 < 0.
# Midrange formulas likewise reduce to linear inequalities.

# Coordinate pure-point obstruction: at most r coordinate centers cannot cover
# all abc basis cells by the union of their tangent coordinate crosses.
for m in range(7,10001):
    R=r(m)
    t=R//7
    assert (m-t)**2>R,(m,R,t)
print('COORDINATE_ONLY_NONSPANNING_VERIFIED_INTEGERS_7_THROUGH_10000')
print('GENERAL_PROOF: for m>=14, r < 7m/2 and (m-floor(r/7))^2 > m^2/4 >= 7m/2 > r; m=7..13 finite checked')
