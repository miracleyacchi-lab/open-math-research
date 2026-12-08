"""Independent exact control for two actual external arms on three anchors."""
from pathlib import Path
import argparse
import hashlib
import json
import numpy as np

HERE = Path(__file__).resolve().parent


def rref(matrix, prime):
    a = np.array(matrix, dtype=np.int64, copy=True) % prime
    pivots = []
    row = 0
    for col in range(a.shape[1]):
        nz = np.flatnonzero(a[row:, col])
        if len(nz) == 0:
            continue
        pick = row + int(nz[0])
        a[[row, pick]] = a[[pick, row]]
        a[row] = a[row] * pow(int(a[row, col]), -1, prime) % prime
        other = np.flatnonzero(a[:, col])
        other = other[other != row]
        a[other] = (a[other] - a[other, col, None] * a[row]) % prime
        pivots.append(col)
        row += 1
        if row == a.shape[0]:
            break
    return a, pivots


def rank(a, p):
    return len(rref(a, p)[1])


def null(a, p):
    reduced, piv = rref(a, p)
    free = [j for j in range(reduced.shape[1]) if j not in set(piv)]
    out = np.zeros((reduced.shape[1], len(free)), dtype=np.int64)
    for k, col in enumerate(free):
        out[col, k] = 1
        for i, j in enumerate(piv):
            out[j, k] = -reduced[i, col] % p
    assert np.all(np.asarray(a, dtype=np.int64) @ out % p == 0)
    return out


def det(a, p):
    a = np.array(a, dtype=np.int64, copy=True) % p
    assert a.shape[0] == a.shape[1]
    out = 1
    for j in range(len(a)):
        nz = np.flatnonzero(a[j:, j])
        if len(nz) == 0:
            return 0
        i = j + int(nz[0])
        if i != j:
            a[[i, j]] = a[[j, i]]
            out = -out
        z = int(a[j, j])
        out = out * z % p
        a[j] = a[j] * pow(z, -1, p) % p
        for i in range(j + 1, len(a)):
            a[i] = (a[i] - a[i, j] * a[j]) % p
    return out % p


def first(y, z, a=3):
    return np.array([np.kron(np.kron(x, y), z) for x in np.eye(a, dtype=np.int64)])


def tangent(x, y, z):
    rows = list(first(y, z, len(x)))
    rows += [np.kron(np.kron(x, b), z) for b in np.eye(len(y), dtype=np.int64)]
    rows += [np.kron(np.kron(x, y), c) for c in np.eye(len(z), dtype=np.int64)]
    return np.array(rows, dtype=np.int64)


def cross_rows(X, Y, W, Z):
    rows = []
    for x, y in zip(X, Y):
        rows += [np.kron(np.kron(x, y), c) for c in np.eye(6, dtype=np.int64)]
    for x, z in zip(W, Z):
        rows += [np.kron(np.kron(x, b), z) for b in np.eye(6, dtype=np.int64)]
    return np.array(rows, dtype=np.int64)


def make_recipe():
    source = json.loads((HERE / "sources/TAGGED_CROSS_TEMPLATE_CHECKS.json").read_text())
    base = source["checks"][0]["actual_factors"]
    rng = np.random.default_rng(2026120819)
    return {
        "base": base,
        "first_transforms": rng.integers(0, 31, (3, 3, 3)).tolist(),
        "evaluation_y": rng.integers(0, 31, (3, 6)).tolist(),
        "evaluation_z": rng.integers(0, 31, (3, 6)).tolist(),
        "cross_probe_y": rng.integers(0, 31, (6, 8, 6)).tolist(),
        "cross_probe_z": rng.integers(0, 31, (6, 8, 6)).tolist(),
    }


def run(recipe, p, dense=False):
    base = {k: np.asarray(v, dtype=np.int64) for k, v in recipe["base"].items()}
    transforms = np.asarray(recipe["first_transforms"], dtype=np.int64)
    eval_y = np.asarray(recipe["evaluation_y"], dtype=np.int64)
    eval_z = np.asarray(recipe["evaluation_z"], dtype=np.int64)
    cp_y = np.asarray(recipe["cross_probe_y"], dtype=np.int64)
    cp_z = np.asarray(recipe["cross_probe_z"], dtype=np.int64)
    kernels, Xs, tagged_dets, normals, evaluation_maps, tag_maps = [], [], [], [], [], []
    own_global, ext_global = [], []
    for g in range(3):
        S = transforms[g] % p
        assert det(S, p)
        X = base["X"] @ S.T % p
        u = S @ base["u"] % p
        Y, Z = base["Y"] % p, base["Z"] % p
        C = np.vstack([tangent(X[i], Y[i], Z[i]) for i in range(7)]
                      + [first(Y[i], Z[i]) for i in range(7, 12)]) % p
        K = null(C, p)
        assert K.shape == (108, 2)
        E = first(eval_y[g], eval_z[g]) @ K % p
        assert rank(E, p) == 2
        normal = null(E.T, p)
        assert normal.shape == (3, 1)
        J = np.array([np.kron(np.kron(u, Y[7]), Z[8]),
                      np.kron(np.kron(u, Y[8]), Z[7])]) % p
        tagged_det = det(J @ K % p, p)
        assert tagged_det
        kernels.append(K)
        Xs.append(X)
        evaluation_maps.append(E)
        normals.append(normal[:, 0])
        tagged_dets.append(tagged_det)
        tag_maps.append(J @ K % p)
        for i in range(12):
            y, z = np.zeros(18, dtype=np.int64), np.zeros(18, dtype=np.int64)
            y[6*g:6*g+6], z[6*g:6*g+6] = Y[i], Z[i]
            if i < 7:
                own_global.append((X[i], y, z))
            else:
                ext_global.append((y, z))
    normal_det = det(np.array(normals), p)
    assert normal_det

    cross_prefixes = []
    index = 0
    for g in range(3):
        for h in range(3):
            if g == h:
                continue
            C = cross_rows(Xs[g], base["Y"][:7] % p,
                           Xs[h], base["Z"][:7] % p) % p
            rs = [rank(C, p)]
            assert rs[0] == 84
            for i in range(8):
                C = np.vstack([C, first(cp_y[index, i], cp_z[index, i])]) % p
                rs.append(rank(C, p))
                assert rs[-1] == 84 + 3*(i+1)
                y, z = np.zeros(18, dtype=np.int64), np.zeros(18, dtype=np.int64)
                y[6*g:6*g+6] = cp_y[index, i]
                z[6*h:6*h+6] = cp_z[index, i]
                ext_global.append((y, z))
            cross_prefixes.append({"ordered_anchors": [g, h], "ranks": rs})
            index += 1
    assert len(own_global) == 21 and len(ext_global) == 63

    Kglobal = np.zeros((972, 6), dtype=np.int64)
    for g, K in enumerate(kernels):
        for i in range(3):
            for j in range(6):
                for k in range(6):
                    Kglobal[(i*18+6*g+j)*18+6*g+k, 2*g:2*g+2] = K[(i*6+j)*6+k]
    original = np.vstack([tangent(x, y, z) for x, y, z in own_global]
                         + [first(y, z) for y, z in ext_global]) % p
    assert np.all(original @ Kglobal % p == 0)
    assert rank(Kglobal, p) == 6
    pooled = []
    for g, h in [(0, 1), (1, 2)]:
        y, z = np.zeros(18, dtype=np.int64), np.zeros(18, dtype=np.int64)
        y[6*g:6*g+6], z[6*g:6*g+6] = eval_y[g], eval_z[g]
        y[6*h:6*h+6], z[6*h:6*h+6] = eval_y[h], eval_z[h]
        pooled.append(first(y, z) % p)
    response = np.vstack(pooled) @ Kglobal % p
    expected = np.zeros((6, 6), dtype=np.int64)
    expected[:3, :2], expected[:3, 2:4] = evaluation_maps[0], evaluation_maps[1]
    expected[3:, 2:4], expected[3:, 4:6] = evaluation_maps[1], evaluation_maps[2]
    assert np.array_equal(response, expected)
    response_det = det(response, p)
    assert response_det
    two_anchor_map = response[:3, :4]
    two_anchor_kernel = null(two_anchor_map, p)
    assert rank(two_anchor_map, p) == 3
    assert two_anchor_kernel.shape == (4, 1)
    assert rank(two_anchor_kernel[:2], p) == rank(two_anchor_kernel[2:], p) == 1
    one_tag = np.zeros((2, 4), dtype=np.int64)
    one_tag[:, :2] = tag_maps[0]
    assert rank(np.vstack([two_anchor_map, one_tag]), p) == 4
    odd_tags = np.zeros((4, 6), dtype=np.int64)
    odd_tags[:2, :2], odd_tags[2:, 4:6] = tag_maps[0], tag_maps[2]
    odd_response = np.vstack([response[:3], odd_tags]) % p
    assert rank(odd_response, p) == 6
    dense_rank = rank(np.vstack([original, *pooled]), p) if dense else None
    if dense:
        assert dense_rank == 972
    return {"prime": p, "local_partial_ranks": [106]*3,
            "local_extra_arm_ranks": [2]*3, "tagged_determinants": tagged_dets,
            "image_plane_normals_determinant": normal_det,
            "cross_sector_prefixes": cross_prefixes,
            "global_format": [3,18,18], "own_count": 21,
            "baseline_external_count": 63, "additional_external_count": 2,
            "baseline_rank_from_exact_sector_decomposition": 966,
            "literal_baseline_annihilates_block_kernel": True,
            "pooled_response": response.tolist(), "pooled_response_determinant": response_det,
            "odd_extra_arm_control": {"two_anchor_rank":3,"residual_dimension":1,
                                       "projection_to_each_anchor_rank":1,"one_tag_augmented_rank":4,
                                       "three_anchor_one_arm_two_tags_rank":6,
                                       "actual_reduced_rows":odd_response.tolist()},
            "dense_original_augmented_rank": dense_rank}


def arithmetic():
    count = 0
    for v in range(1, 1001):
        for e in range(0, (2*v+2)//3+4):
            w = max(0, v-(3*e)//2)
            lower = max(0, 2*v-3*e)
            assert w == (lower+1)//2
            removed = min(v, (3*e)//2)
            assert (2*removed+2)//3 <= e
            assert v-removed == w
            count += 1
    a,m,r,G,D,v,t,pairs = 27,36,361,7,3,4,27,7
    r0 = m*(m+2-2*v)//3
    e = r-r0
    w = max(0,v-(3*e)//2)
    assert a==3*G+2*D and r==G*(m+v)+D*t
    assert 2*pairs<=t<=m and r-t>=m*(m-t)+pairs
    assert D*pairs==G*w<G*v
    assert r == (a*m*m+a+2*m-3)//(a+2*m-2)
    return {"rounding_and_packing_cases": count,
            "critical_example": {"a":a,"m":m,"r":r,"G":G,"D":D,"v":v,
                                 "t_per_donor":t,"pairs_per_donor":pairs,"extra_arms":e,
                                 "new_pairs_per_receiver":w,"old_total_demand":G*v,
                                 "new_total_demand":G*w}}


if __name__ == "__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--dense", action="store_true")
    args=ap.parse_args()
    recipe=make_recipe()
    results=[]
    for prime in [1009,1013]:
        results.append(run(recipe,prime,dense=args.dense and prime==1009))
        print(json.dumps({"prime":prime,"pooled_determinant":results[-1]["pooled_response_determinant"],
                          "dense_rank":results[-1]["dense_original_augmented_rank"]}),flush=True)
    out={"status":"PASS","same_integral_recipe_for_both_primes":True,
         "script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
         "checks":results,"arithmetic":arithmetic()}
    (HERE/"ACTUAL_FACTOR_RECIPE.json").write_text(json.dumps(recipe,indent=2)+"\n")
    (HERE/"VERIFICATION.json").write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps({"status":"PASS","arithmetic":out["arithmetic"]}),flush=True)
