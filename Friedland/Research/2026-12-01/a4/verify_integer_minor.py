#!/usr/bin/env python3
"""Independent exact-integer 36x36 tangent certificate using SymPy."""
import sympy as sp
from verify_a4_base import X,Y,Z,entry,matrix,pivots_minor_mod

def main():
    cols,moddet=pivots_minor_mod(matrix())
    tangent=sp.Matrix([[int(entry(t,i,j,k,4,v)) for t in range(5) for v in range(10)] for i in range(4) for j in range(3) for k in range(3)])
    exact=tangent[:,cols].det(method='domain-ge')
    assert int(exact)==-25624958282852047257600000
    assert int(exact)%101==moddet==24
    print('A4_BASE_INTEGER_DETERMINANT_ACCEPTED',exact,'mod101=',moddet)

if __name__=='__main__':main()
