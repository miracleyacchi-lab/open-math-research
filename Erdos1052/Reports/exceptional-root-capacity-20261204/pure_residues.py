#!/usr/bin/env python3
"""Exact least center charge in the pure-low-leaf relaxation.
Compare additive subset sums to independent multiplicative subset products.
"""
import json
from audit import admissible, smallprime, log5
from independent import keep, canon

TS = (21, 23, 27, 29, 33, 34, 40, 48, 64, 96, 128, 256)

def run(T):
    modulus = 1 << T
    mask = modulus - 1
    order = 1 << (T - 2)
    hs = [h for h in range(3, T, 2) if smallprime(h) and admissible((1 << h) - 1)]
    independent_hs = [h for h in range(3, T, 2) if smallprime(h) and keep((1 << h) - 1)]
    assert hs == independent_hs
    logs = [log5((1 << h)-1, T) for h in hs]
    target = -log5(3,T) % order
    sums = [0]
    for l in logs:
        sums += [(s+l)%order for s in sums]
    charges = [(target-s)%order for s in sums]
    best = min(charges)
    witness_index = charges.index(best)
    witness = [h for i,h in enumerate(hs) if witness_index>>i&1]
    # Direct independent subset enumeration and multiplicative verification.
    # Each residue has one exponent in [0, order); checking pow verifies
    # the unique exponent without relying on the additive computation.
    checks = 0
    for bits,w in enumerate(charges):
        x = 3
        for i,h in enumerate(independent_hs):
            if bits>>i&1:
                x = x*((1<<h)-1)&mask
        assert canon(x,mask)*pow(5,w,modulus)&mask == 1
        checks += 1
    return {"T": T, "allowed_exponents": hs, "subsets": len(charges),
            "min_center_charge": best, "minimizing_subset": witness,
            "direct_checks": checks}

if __name__ == '__main__':
    rows = [run(T) for T in TS]
    assert rows[0]['min_center_charge']==7485
    assert next(r for r in rows if r['T']==33)['min_center_charge']==25788341
    print(json.dumps(rows,indent=2))
