"""Exact actual five-slice satellite jet/prefix templates (exploratory).

This script never replaces actual shared factor entries by arbitrary rows.
The local projected coordinates retain the anchor and its two ordered
cross sectors with every satellite. Satellite diagonal and inter-satellite
sectors are full by the prior variable-d theorem, and are factored out.
Every jet is a literal first derivative of a constant local dependence.
"""
import argparse
import json
import random
import time

import numpy as np


class Basis:
    def __init__(self, p):
        self.p = p
        self.rows = {}

    def put(self, v):
        p = self.p
        v = np.asarray(v, dtype=np.int64).copy() % p
        while np.any(v):
            i = int(np.flatnonzero(v)[0])
            w = self.rows.get(i)
            if w is None:
                self.rows[i] = v * pow(int(v[i]), -1, p) % p
                return True
            v = (v - int(v[i]) * w) % p
        return False

    def __len__(self):
        return len(self.rows)


def template(v0, satellites, mode, p, seed, pad=0):
    d = 5
    h = v0 + pad
    t0 = v0 + 2 * pad
    b = h + 2 * satellites
    rng = random.Random(seed)
    vec = lambda n: np.array([rng.randrange(p) for _ in range(n)], dtype=np.int64)
    A, Y, Z = np.eye(d, dtype=np.int64), np.eye(b, dtype=np.int64), np.eye(b, dtype=np.int64)
    mask = np.zeros((d, b, b), dtype=bool)
    mask[:, :h, :] = True
    mask[:, :, :h] = True
    keep = np.flatnonzero(mask.ravel())
    prod = lambda x, y, z: np.einsum('i,j,k->ijk', x, y, z).ravel()[keep] % p
    local = lambda x, y, z: np.einsum('i,j,k->ijk', x, y, z).ravel() % p
    N = len(keep)
    B = Basis(p)
    pts = []
    if pad == 0:
        for i in range(h):
            pts.append((vec(d), Y[i], Z[i], None, None, -1))
    else:
        for _ in range(t0):
            pts.append((vec(d), vec(h) @ Y[:h], vec(h) @ Z[:h], None, None, -1))
    for s in range(satellites):
        I = list(range(h + 2 * s, h + 2 * s + 2))
        for _ in range(d):
            pts.append((vec(d), vec(2) @ Y[I], vec(2) @ Z[I], vec(h) @ Y[:h], vec(h) @ Z[:h], s))
    for x, y, z, dy, dz, s in pts:
        for a in A:
            B.put(prod(a, y, z))
        for w in Y:
            B.put(prod(x, w, z))
        for w in Z:
            B.put(prod(x, y, w))
    anchor = 5 * h * h - t0 * (2 * h + 3)
    D0 = anchor + (10 * h - 4 * t0) * satellites
    if len(B) != N - D0:
        return {"error": "base", "rank": len(B), "expected": N - D0}
    jet_gains = []
    for s in range(satellites):
        I = list(range(h + 2 * s, h + 2 * s + 2))
        C = {}
        before = len(B)
        for x, y, z, dy, dz, ss in pts:
            if ss != s:
                continue
            yy, zz = y[I], z[I]
            local_eye = np.eye(2, dtype=np.int64)
            rows = [(local(a, yy, zz), (prod(a, dy, z) + prod(a, y, dz)) % p) for a in A]
            rows += [(local(x, local_eye[j], zz), prod(x, Y[I[j]], dz)) for j in range(2)]
            rows += [(local(x, yy, local_eye[j]), prod(x, dy, Z[I[j]])) for j in range(2)]
            for row, drow in rows:
                row, drow = row.copy() % p, drow.copy() % p
                while np.any(row):
                    i = int(np.flatnonzero(row)[0])
                    q = C.get(i)
                    if q is None:
                        inv = pow(int(row[i]), -1, p)
                        C[i] = (row * inv % p, drow * inv % p)
                        break
                    coefficient = int(row[i])
                    row = (row - coefficient * q[0]) % p
                    drow = (drow - coefficient * q[1]) % p
                else:
                    B.put(drow)
        jet_gains.append(len(B) - before)
        if len(C) != 20 or len(B) - before != 15:
            return {"error": "jet", "satellite": s, "diagonal_rank": len(C), "gain": len(B) - before}
    D = D0 - 15 * satellites
    if mode == 'cross':
        for a in A:
            for y in Y[:h]:
                for z in Z[:h]:
                    B.put(prod(a, y, z))
        D -= anchor
    if len(B) != N - D:
        return {"error": "normalized", "rank": len(B), "expected": N - D}
    prefixes = []
    for e in range(1, (D + 4) // 5 + 1):
        y, z = vec(b), vec(b)
        for a in A:
            B.put(prod(a, y, z))
        prefixes.append(len(B) - (N - D))
        if prefixes[-1] != min(D, 5 * e):
            return {"error": "prefix", "index": e, "gain": prefixes[-1], "expected": min(D, 5 * e)}
    return {"v0": v0, "h": h, "pad": pad, "satellites": satellites, "mode": mode, "prime": p,
            "seed": seed, "projected_dimension": N, "conormal_dimension": D,
            "jet_gains": jet_gains, "prefix_ranks": prefixes}


def ordinary_cross(v0, pad, satellite, p, seed):
    """An anchor or satellite crossed with a distinct S5 block."""
    d, c = 5, 5
    b = 2 if satellite else v0 + pad
    own = 5 if satellite else v0 + 2 * pad
    N = d * b * c
    rng = random.Random(seed)
    vec = lambda n: np.array([rng.randrange(p) for _ in range(n)], dtype=np.int64)
    A, Y, Z = np.eye(d, dtype=np.int64), np.eye(b, dtype=np.int64), np.eye(c, dtype=np.int64)
    prod = lambda x, y, z: np.einsum('i,j,k->ijk', x, y, z).ravel() % p
    marks = [(vec(d), vec(b)) for _ in range(own)] if satellite or pad else [(vec(d), y) for y in Y]
    B = Basis(p)
    for x, y in marks:
        for z in Z:
            B.put(prod(x, y, z))
    for z in Z:
        x = vec(d)
        for y in Y:
            B.put(prod(x, y, z))
    D = N - own * c - c * b
    if len(B) != N - D:
        return {"error": "base", "rank": len(B), "expected": N - D}
    prefixes = []
    for e in range(1, (D + 4) // 5 + 1):
        y, z = vec(b), vec(c)
        for a in A:
            B.put(prod(a, y, z))
        prefixes.append(len(B) - (N - D))
        if prefixes[-1] != min(D, 5 * e):
            return {"error": "prefix", "index": e, "gain": prefixes[-1], "expected": min(D, 5 * e)}
    return {"v0": v0, "pad": pad, "satellite": satellite, "prime": p, "seed": seed,
            "ambient_dimension": N, "conormal_dimension": D, "prefix_ranks": prefixes}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--h', type=int)
    ap.add_argument('--satellites', type=int)
    ap.add_argument('--mode', choices=['joint', 'cross'], default='joint')
    ap.add_argument('--pad', type=int, default=0)
    ap.add_argument('--prime', type=int, default=1009)
    ap.add_argument('--ordinary-cross', action='store_true')
    ap.add_argument('--output')
    args = ap.parse_args()
    cases = [(args.h, args.satellites, args.mode, args.pad)] if args.h is not None else [
        (h, q, 'joint', pad) for h in range(5, 10) for pad in range(3) for q in range(5)
    ] + [(h, 5, 'cross', pad) for h in range(5, 10) for pad in range(3)]
    if args.ordinary_cross:
        cases = [(h, pad, False) for h in range(5, 10) for pad in range(3)] + [(0, 0, True)]
    records = []
    started = time.time()
    for i, case in enumerate(cases):
        for retry in range(10):
            seed = 2026120900 + 100 * i + retry
            if args.ordinary_cross:
                result = ordinary_cross(*case, args.prime, seed)
            else:
                result = template(*case[:3], args.prime, seed, pad=case[3])
            if 'error' not in result:
                break
            print(json.dumps({"case": case, "retry": retry, **result}), flush=True)
        else:
            raise AssertionError((case, result))
        records.append(result)
        print(json.dumps({"case": case, "status": "PASS", "seed": seed,
                          "seconds": round(time.time() - started, 2)}), flush=True)
    if args.output:
        with open(args.output, 'w', encoding='utf-8') as f:
            json.dump({"status": "finite templates only; assembly requires a separate proof",
                       "records": records}, f, indent=2)


if __name__ == '__main__':
    main()
