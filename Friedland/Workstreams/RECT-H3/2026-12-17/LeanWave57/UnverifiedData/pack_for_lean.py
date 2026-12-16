#!/usr/bin/env python3
"""Produce only Lean literals; not a Lean proof or executable Lean job."""
import json, sys
from pathlib import Path
from replay import P, EXTRA, eye, mul, seed, tmul
d=json.loads(Path(sys.argv[1]).read_text())
assert d['p']==P and d['base_det']==741 and d['complement']==EXTRA
I,D=eye(6),eye(36)
points=seed()
M=[tmul(x,y) for x,y in points]+[D[i] for i in EXTRA]
T=d['base_inv']
assert mul(M,T)==D
Q=[]
for j,(x,y) in enumerate(points):
    pivot=j if j<6 else 0
    assert x[pivot] and y[pivot] and not any(x[:pivot]) and not any(y[:pivot])
    E=[tmul(u,y) for i,u in enumerate(I) if i!=pivot]+[tmul(x,u) for i,u in enumerate(I) if i!=pivot]
    v=[row[26:] for row in mul(E,T)]
    assert mul(v,d['quotient_inv'][j])==eye(10)
    Q.append(v)
def packed(xs,b):
    assert all(0<=x<1<<b for x in xs)
    return sum(x<<(b*j) for j,x in enumerate(xs))
def matrix(a): return hex(packed([packed(row,32) for row in a],32*len(a[0])))
def emit(xs): return '['+',\n  '.join(matrix(x) for x in xs)+']'
digits=[u for x,y in points[6:] for u in x+y]
print('import EchoForestBundle40\n\nnamespace RectangularH3.Paper.SmallSeam')
print('open RectangularH3.Wide29.Forest39.Raster')
print('def coordCode : Nat := '+hex(packed(digits,10)))
print('def tCode : Nat := '+matrix(T))
print('def projCodes : List Nat := '+emit(Q))
print('def rinvCodes : List Nat := '+emit(d['quotient_inv']))
print('''def radix : Nat := 4294967296
def coord (j k : Nat) := if j < 6 then (if j = k then 1 else 0)
  else nth 10 coordCode (12*(j-6)+k)
def x (j i : Nat) := coord j i
def y (j i : Nat) := if j < 6 then (if j = i then 1 else 0)
  else coord j (6+i)
def complement : List Nat := [24,25,26,27,29,30,31,32,33,34]
def baseEntry (i k : Nat) := if i < 26 then x i (k/6)*y i (k%6)%1009
  else if complement.getD (i-26) 0 = k then 1 else 0
def pivot (j : Nat) := if j < 6 then j else 0
def omitPivot (t k : Nat) := if k < t then k else k+1
def directionEntry (j i k : Nat) :=
  if i < 5 then
    if k/6 = omitPivot (pivot j) i then y j (k%6) else 0
  else if k%6 = omitPivot (pivot j) (i-5) then x j (k/6) else 0
def tRow (i : Nat) := nth 1152 tCode i
def qRow (j i : Nat) := nth 320 (projCodes.getD j 0) i
def vRow (j i : Nat) := nth 320 (rinvCodes.getD j 0) i
def qEntry := fun j => Bundle.table radix (qRow j)
end RectangularH3.Paper.SmallSeam''')
