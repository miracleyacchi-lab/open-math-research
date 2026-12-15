# Odd block widths: endpoint capacities and a trimmed-rectangle proof

This is a companion to the even-width projected-core theorem. It uses **general full-spark middle factors**, not a fixed path or donor arrangement. The capacity criterion below is independent of parity. The odd-width conclusion is partial; it is not claimed for all odd widths or all of RECT-H3.

Use the same notation: K full tangents, n−K genuine additional middle arms in format A,h,d, over C, with K≤min(A,d) and K≤n≤Ad. Let E=Ad−n, L=A+d−2. Suppose

    h=2q+1,    q≥4,    K=h+D,    1≤D≤floor(q/4).

If A+d>2K, or if q+D is even, the generic span is full **if and only if hE≤KL**. In particular the result does not require extra ambient width proportional to the marks. No finite-field certificates enter the proof.

## 1. Endpoint capacity lemma

Take N surviving cells carrying either one label or two distinct labels from a set of K=h+D. Each pair occurs in at most two cells, as in the marked conormal array. Let n_i count all cells bearing label i; set l=min n_i, u=max n_i. Let b be an integer such that

    u≤b,    2l≥b+2D,    sum n_i≥hb.

Then there is a b-plane W of scalar arrays on those cells such that W⊗H intersects the conormal constraints only at zero, where H has dimension h and λ_i in H* are full spark.

Proof. Assign to label i a forbidden set P_i of b−n_i coordinates out of b, with each coordinate forbidden at most D times. Indeed, assign consecutive positions cyclically, continuing from one label to the next: the total number of positions is at most Db and no set wraps more than once. Write Q_i for the complement. For cell e choose a vector w_e in C^b supported on the intersection of its endpoint sets Q_i.

For each i we can generically arrange that the n_i incident vectors span the entire coordinate subspace on Q_i. To see this, any subcollection of at most 2D incident cells has at least 2D available coordinates in its union whenever nonempty: even one of the allowed sets has size ≥2l−b≥2D. A larger subcollection containing a singleton has all n_i coordinates in its union. Otherwise it involves more than D different other labels, since a pair occurs at most twice. No coordinate in Q_i is forbidden by all these other labels, so again the union is Q_i. Thus Hall's condition holds. A system of distinct representatives supplies a nonzero determinant by specializing to coordinate vectors. Intersect these nonempty determinant opens for all i in the same product of coordinate spaces.

For each coordinate j at least K−D=h labels have j in Q_i. Therefore the vectors λ_i⊗w_e for all incidences i in e span H*⊗C^b, coordinate by coordinate. In particular the N-by-b matrix with rows w_e has column rank b. Its column space W has the asserted property by the same spanning statement.

## 2. Leaving selected cells for the last stage

The projection lemma of §2 of the even-width proof says that on a support with v incident row and column vertices and g connected components, arbitrary scalar kernels of dimension at most v−g−1 can be used to test open full-rank conditions. We will use it also in this form:

In an initial rectangle, keep c cells unconstrained for a later stage. For the other cells exhibit a scalar kernel W of dimension b as in §1. If b+c is within the rectangle's projection cap, use the test kernel W direct sum the entire coordinate space on those c cells. This phase kills everything in the rectangle except those c cells, which remain free subject to their original endpoint constraints. The rectangle costs its area minus b+c actual evaluations.

The assertion here concerns the **combined** rank after the later evaluations are chosen. In the test kernel the first stage can be an arbitrary scalar linear map. Fix successful later evaluations. Full rank of all constraints together is open in the first-stage kernel, by Grassmann charts or minors. By density choose an actual first-stage kernel in this open. Thus one does not assume the limiting kernel itself has a decomposable annihilator or that an actual first stage alone vanishes on the retained cells.

## 3. Two stages with no rounding loss

Kill the unmarked corner first. As in the even-width proof set aside any number of full h-index mixed strips to be evaluated **last**, so that the remaining number s of unmarked indices satisfies 0≤s≤h. If q+D is odd, choose 1≤s≤h; this is possible by hypothesis. Those full strips use the exact dimension budget via the full-spark strip theorem (the strip argument works unchanged for odd h).

Partition the marked labels into U,V of sizes u=q+1 and v=q+D. For both stages the ambient list of labels is the same K=h+D. Let

    f = floor((2D(D−1)+sD)/h) ≤ 2D,
    B = floor((2K(K−1)+sK)/h) = 4q+4D+s+f.

The equality follows by expanding K=h+D. Let b_1 be the savings used in the first stage and b_2=B−b_1.

**Even v.** Start with U-by-V. Retain a matching of v/2 cells (possible since v≤2u). On all other cells take b_1=v. The number of incidences is 2(uv−v/2)=hb_1. The endpoint loads are between q and v, so §1 applies by 2q≥v+2D. Section 2 applies since b_1+v/2≤u+v−2, using v≤2q−2.

The second stage consists of all remaining marked off-diagonal cells, including the retained matching, and all sK mixed cells. Here

    b_2=3q+3D+s+f,
    2q+D+s ≤ n_i ≤ 3q+2D+s.

Indeed each load begins at 2(K−1)+s and drops by v or u, except that each matching endpoint recovers one. Hence the upper bound is ≤b_2, and twice the lower bound is ≥b_2+2D because q+s≥3D+f. For the last inequality, use f≤(2D(D−1)+sD)/h≤D+s, and q≥4D.

**Odd v.** Use one of the unmarked indices as an extra column (transpose if needed). Start with the u-by-(v+1) rectangle comprising U-by-V and that mixed column. Retain D cells of the mixed column, and take b_1=v+1. There are 2uv+(u−D)=hb_1 incidences on the processed cells. Their endpoint loads are between q+1 and v+1. Thus §1 applies since 2(q+1)≥v+1+2D, and §2 applies since b_1+D≤u+v−1.

For the remaining marked and mixed cells we have

    b_2=3q+3D+s−1+f,
    2q+D+s−1 ≤ n_i ≤ 3q+2D+s−1.

A U-label lost v or v+1 incidences, and a V-label lost u. The upper bound is ≤b_2. Twice the lower bound is ≥b_2+2D because q+s−1≥3D+f: indeed 2D(D−1)/h≤D−1 and sD/h≤s.

In either case the second incidence count is at least hb_2 because the first stage consumed exactly hb_1. Its support is connected on all 2K+s vertices: the off-diagonal squares within U and V are connected, the untouched V-by-U rectangle joins them, every unmarked index is attached, and the special mixed column in the odd case has D≥1 retained cells as well as its untouched V entries. The projection cap 2K+s−2 is at least b_2 by q≥4D and f≤2D. Thus §§1–2 give the desired joint rank. Since b_1+b_2=B and the separated full strips have integral savings, the total evaluation count is Ad−K−floor(KL/h), proving sufficiency. Necessity is the usual dimension count. All grids and simultaneous block applications are as in the even-width proof.

## 4. Limits and arithmetic regression

These sufficient conditions are not proposed as necessary for odd blocks. In particular the endpoint lemma does not address every valid load profile. No Lean or official checker result is claimed.

```python
"""Regression of general bounds only. No tensor ranks are sampled."""
def audit(q,D,s):
    h=2*q+1; K=h+D; u=q+1; v=q+D
    odd=v%2
    assert not odd or s>=1
    def criterion(b,lo,hi):
        assert hi<=b and 2*lo>=b+2*D
    b1=v+odd
    b2=(2*K*(K-1)+s*K)//h-b1
    if not odd:
        assert b1+v//2<=K-2
        assert 2*(u*v-v//2)==h*b1
        criterion(b1,q,v)
        criterion(b2,2*q+D+s,3*q+2*D+s)
    else:
        assert b1+D<=K-1
        assert 2*u*v+(u-D)==h*b1
        criterion(b1,q+1,v+1)
        criterion(b2,2*q+D+s-1,3*q+2*D+s-1)
    assert b2<=2*K+s-2

if __name__=="__main__":
    checked=0
    for q in range(4,81):
        for D in range(1,q//4+1):
            for s in range((q+D)%2,2*q+2):
                audit(q,D,s)
                checked+=1
    print(checked,"odd-width bookkeeping cases passed")
```

Observed: `85690 odd-width bookkeeping cases passed`. These are arithmetic checks on the proof inequalities; the argument above is uniform.
