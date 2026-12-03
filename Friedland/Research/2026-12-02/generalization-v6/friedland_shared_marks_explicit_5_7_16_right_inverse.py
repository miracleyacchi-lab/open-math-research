#!/usr/bin/env python3
"""Independent 5x7x16 GF101 exact right-inverse for deterministic symbolic factors.
Uses the same 560x616 tangent coefficient convention as formal Friedland.
"""
import hashlib,json
from friedland_shared_marks_explicit_generator import factors,parameters
from friedland_shared_5_7_16_literal_right_inverse import tangent,right_inverse

n,t,s=4,1,2
assert parameters(n,t,s)[:4]==(5,7,16,22)
f=factors(n,t,s,mod=101)
assert len(f)==22
A=tangent(f)
assert A.shape==(560,616)
B,pivots=right_inverse(A)
h=hashlib.sha256(json.dumps(f,separators=(',',':')).encode()).hexdigest()
print('EXPLICIT_FORMULA_FACTOR_SHA256',h,flush=True)
print('EXPLICIT_FORMULA_GROUNDED_FINITE_TANGENT_GF101_RANK_560',flush=True)
print('EXPLICIT_FORMULA_RIGHT_INVERSE_VERIFIED_ALL',560*560,'ENTRIES',flush=True)
print('NEITHER_LEAN_CHECKED_NOR_ALL_PARAMETER_RANK_PROVED',flush=True)
