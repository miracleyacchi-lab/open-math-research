#!/usr/bin/env python3
"""Recompute concrete normalized readback from Lean source literals.

This is independent exact arithmetic, not a Lean/kernel result. The
Lean symbolic transport and its concrete assertions still need replay.
"""
from pathlib import Path
from ast import literal_eval
import re
import sys

here = Path(__file__).resolve().parent
archive = Path(sys.argv[1]) if len(sys.argv) == 2 else Path('/tmp/h3-paired187/two/TwoTicketRank187.lean')
p = 65521

def array(path, ident):
    text = path.read_text()
    m = re.search(r'\bdef ' + re.escape(ident) + r'\b[^\n]*:=\s*#\[', text)
    assert m, (path, ident)
    k = m.end() - 1
    for i in range(k, len(text)):
        if text[i] == '[':
            if i == k:
                depth = 0
            depth += 1
        elif text[i] == ']':
            depth -= 1
            if depth == 0:
                return literal_eval(text[k : i+1].replace('#', ''))
    raise ValueError((path, ident))

get = lambda module, key: array(here / (module + '.lean'), key)
tr = lambda A: [list(col) for col in zip(*A)]
I = lambda k: [[int(i == j) for j in range(k)] for i in range(k)]
def mul(A, B):
    assert all(len(row) == len(B) for row in A)
    assert len(set(map(len, B))) == 1
    return [[sum(a*b for a,b in zip(row,col,strict=True)) % p for col in tr(B)] for row in A]

raw_digits = [row for k in range(12) for row in get('Seat36Raw188', 'digitsRaw'+str(k))]
intervals = [*range(84),*range(539,548),*range(637,722)]
R = dict(zip(intervals, raw_digits, strict=True))
assert all(row == [pow(48271,71*i+j+1,2147483647)%p for j in range(71)] for i,row in R.items())

count = 0
def check_chart(A, module, n, k):
    global count
    P = get(module, 'pivot')
    V = get(module, 'inverse')
    B = get(module, 'free')
    U = get(module, 'upper')
    assert len(P) == len(B) == len(V) == len(U) == len(A) == n
    assert [l+r for l,r in zip(P,B,strict=True)] == A, module
    assert mul(P,V) == I(n), module
    assert mul(P,U) == [[(-a)%p for a in row] for row in B], module
    assert all(len(row) == k for row in U)
    count += 1
    return U + I(k)

Q = check_chart([R[i] for i in range(42,84)], 'Seat36ChartReceiver188', 42, 29)
T = {}
for i,succ,head,l,e,k in [(16,0,679,29,11,3),(15,679,637,28,13,1)]:
    s = 71-l
    S = check_chart([R[j] for j in range(succ,succ+s)], f'Seat36ChartSuccessor{i}188', s, l)
    owner = [R[j] for j in range(head,head+l+14)]
    W = check_chart(tr(mul(owner,S)), f'Seat36ChartDonor{i}188', l, 14)
    X = check_chart(W[l:l+e], f'Seat36ChartTail{i}188', e, k)
    T[i] = mul(tr(mul(W[:l],X)),owner[:l])
    assert T[i] == get(f'Seat36BindTicket{i}188', 'digitsTicket')

orderSrc = (here.parent / 'norm' / 'Seat36Order188.lean').read_text()
pure = [int(i) for i in re.search(r'\(#\[([\s0-9,]+)\] : Array \(Fin 722\)\)',orderSrc)[1].split(',')]
order = [int(i) for i in re.search(r'\(#\[([\s0-9,]+)\] : Array \(Fin 29\)\)',orderSrc)[1].split(',')]
assert sorted(order) == list(range(29))
slots = [R[i] for i in pure] + T[16] + T[15]
assembled = [slots[i] for i in order]
assert assembled == get('Seat36BindRows188','digitsRows')
N = mul(assembled,Q)
assert N == get('Seat36Scaling188','norm')
rho = get('Seat36Scaling188','factors')
assert all(0 < s < p for s in rho)
actual = [[(a*s) % p for a in row] for row,s in zip(N,rho,strict=True)]
assert actual == array(archive, 'exactValues')
assert mul(actual,array(archive, 'inverseValues')) == I(29)
print(f'{len(R)} literal raw rows and {count} pivot/free/normalize blocks agree.')
print('Both literal nested products, all 29 ordered rows and all 841 scaled seat entries agree.')
print('Independent exact arithmetic only; Lean remains unverified here.')
