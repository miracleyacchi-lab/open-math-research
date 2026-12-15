#!/usr/bin/env python3
"""Exact algebra only; this does not test any geometric rank."""
import sympy as S
D, L, Q, H, w, j, n, nu, sig, delta = S.symbols("D L Q H w j n nu sig delta")
m, c, E, r = L-w-j, L+D, Q*L, (L+D)*Q+sig/L
p = E-H
g = p-w
orig = r*m - nu - sig - (c-w)*H - g*(m-n)
exact = (Q*D*m + w*m + (E-w)*n
         - (D+j+n)*H - nu - sig*(1-m/L))
assert S.cancel(orig-exact) == 0
print("original flag: exact H rewrite verified")
improved = r*m-nu-sig-(c-w)*H-g*(m-delta)
exact_H = w*m-Q*j*m-nu-sig*(1-m/L)+g*delta-(D+j)*(H-Q*m)
assert S.cancel(improved-exact_H) == 0
print("improved flag: exact excess rewrite verified")
exact_P = (D+j)*p - ((r-E-m)*w+r*j+nu) + g*delta
assert S.cancel(improved-exact_P) == 0
print("improved flag: exact p_Z rewrite verified")
dual = (D+j+n)*p - (Q*(D*w+c*j)-w*m+w*n) - nu -sig*(1-m/L)
assert S.cancel(orig-dual) == 0
print("original flag: exact p_Z rewrite verified")
