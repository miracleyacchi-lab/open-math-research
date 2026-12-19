# EARLY：第二ギャップ固定例

本資料は長方形H3・第4版の非圧縮単体引継ぎです。

## 外部AI向け仕様 E — 長方形H3 early：第2ギャップ残存1件を実接写像に接続

Repository: https://github.com/miracleyacchi-lab/open-math-research/tree/d367950139538e540e52769a5f49dd9bf3ef0db7 。Lean 4.33.1、mathlib 0df444a360eaa60ab8c11dca51a86af692955474。下記の相対パスの基準は Friedland/Workstreams/RECT-H3。

## 目標・不変条件

公式根は OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3。Strict(a,b,c) は 4≤a≤b<c<(a−1)(b−1)、L=a+b−2、R=ceil(abc/(L+c))、E=ab−R。元の微分は各 j の uⱼ⊗yⱼ⊗zⱼ+xⱼ⊗vⱼ⊗zⱼ+xⱼ⊗yⱼ⊗wⱼ の和。GridSpan a b c R は、x,y,z を Fin(2abc+1) から先に選び、すべての複素テンソルに対する複素速度を得る。SpanAt a b c = ComplexSpan a b c (expected a b c)。定義、厳密上端、量化の順番は変更禁止。

Target.lean の宣言順4番:
    PaperInputs.early : ∀ {a b c : ℕ}, Strict a b c →
      c ≤ L a b + 4 → SpanAt a b c
PaperOrder126.lean の早期優先 residual callback:
    ∀ {a b c}, Need P a b c → c ≤ L a b+4 → Goal a b c
Goal は固定RでのGridSpan、Need は strict・active P・Cap P・第三ギャップ残域を保持する。既存の U を狭めない。

## 元論文の道筋・既証明

固定[early 統合ノート](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-Integrated/Early/EARLY.md) §1 の6分岐 c<L、c=L、c=L+1,2,3,4 を維持する。数学的主張と Lean 終端を混同しない。
- 短軸: 1143b1e84bb5064a036af022f064d35b68c583e2、2026-12-16/complete-short-axis-and-unbounded-ratio-three/PROOF.md。幅 b→b+2、c→c+2、R→R+a の G59 lift は短軸 surplus S=ab−2R が同じ plateau 内だけ。cを縮める固定R投影とは別。
- 対角: 406860f29b06ae98dba887dbedf753496ea0803d、2026-12-15/diagonal-threshold-and-larger-defect-free-band/BOUNDARY.md。偶数側は実 matching、奇‐奇側は2D/3Dブロックと独立代表の同時配置。奇‐奇全域の Lean 端点は既成扱いしない。
- +1: 86a6ee8426471beec4089b22aa4eda229bd8e4aa、2026-12-16/first-gap-and-widthfree-third/FIRST_GAP.md。+2: 6ca201c9358e479bda99f089e3dc1501e9db60e8、2026-12-16/second-gap-and-donor-packing-limits/SECOND_GAP.md。+3: 141001c10a68f0a6627a01fb447b7a6a893048dd、2026-12-16/balanced-hessian-and-third-gap/THIRD_GAP.md。+4: 43bae3607abe7242e4c23cc53e7fd4f7fe8072a9、2026-12-16/eleven-hundred-and-fourth-gap/FOURTH_GAP.md。+3 と E≤3b は別。各源は実tangentの十分条件と有限補集を扱い、整数選択だけでrankを出さない。

既存 Lean:
- RectangularH3.Backwards107.early_even_diagonal_grid127 : Strict a b c → EarlyEvenDiagonalHit127 a b c → GridSpan a b c (expected a b c)。Hit は (Even a ∨ Even b) ∧ c≤L a b ∧ expected a b c=expected a b (L a b)。
- RectangularH3.Backwards107.known_unified_grid109 と third_wing_unified_grid110 は既存 Hit に使用。後者は ThirdWingUnifiedHit110 a b → GridSpan a b (a+b+1) (expected a b (a+b+1))。third_gap_after_wing_aop110 の thin/neg は必須入力で、+3全域ではない。
- RectangularH3.Backwards107.short_five_plus_one136 : (5≤b) → Goal 5 b (b+1)。
- 追加の局所両検証ソースが配布されている場合のみ再利用: RectangularH3.Packet.early_fourth_odd_strip_grid（a=2k+1, k≥2, b≤2k+4,c=L+4,Strict）、early_fourth_even_grid（k≥5,a=2k,b=2k+1,c=4k+3,Strict）、early_third_odd_width_grid（1≤u≤6,3u≤m,a=m+u,b=2m+1,c=3m+u+2,Strict）。これらは全 early ではなく、固定チェックアウトに収録されていない場合は存在を仮定しない。

## 独立して実行できる小課題 E1

(a,b,c)=(11,17,28) の1例に固定し、出力は次の標準型:
    theorem second_gap_11_17_28_grid :
      RectangularH3.GridSpan 11 17 28 (RectangularH3.expected 11 17 28)

1. 次を単独で再生（Python 3 + NumPy）。
    git checkout 6ca201c9358e479bda99f089e3dc1501e9db60e8
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python Friedland/Workstreams/RECT-H3/2026-12-16/second-gap-and-donor-packing-limits/second_gap_residual.py
   スクリプトSHA256 e371ca4ed21c30a7b7df3758c98f5da31f4f8793b591dfbe090790249fe5c06c。独立にPythonを再実行し F_1009、R=97、M=[8,9,9,9,9,8,9,9,9,9,9]、seed=7、ordinary base 数873、normalized residual 63行×61列の完全列階数、SHA256-u16le=09a92bf782b67d1786dcbed5ec18ebbeb26128d063453c17db28470dbb5bf207 を確認済み。これはPython整数リプレイであり、Lean/実ambient rankの承認ではない。
2. Y_g=[I;B_g]、P_g=[−B_g I]、Z_g、Q_g、owner index、V_g をそのまま Lean の実 row descriptors に出す。P_gY_g=0、Q_g[Z_g,Z_(g−1)]=0、ordinary残差 O の right/left kernel、e_i の本来の係数、補正列 −G[:,i]·U を別々に照合する。全gは一つのraw配置から生成する。
3. 61 independent column certificate を再利用し、実接の先頭係数または実Schur補行列だと形式化。F1009 における逆行列ピボットを確認し、元接多項式の整数係数と必要な分母を明示して、局所化後の標数0で非零を結論する。有限体の行基本変形結果を直接 ℂ にliftしてはいけない。ここが欠けるなら最初の未証明型と具体的失敗のみ報告。
4. 複素接 span を得たら RectangularH3.grid_of_complex を使う。このleafのみ追加。条件・元の定義・他領域は変更しない。

提出物: Leanソース、SHA256、厳格Leanと独立 leanchecker の結果、print axioms。標準3公理のみ、native_decide・sorry/admit・新公理禁止。1件の合格はearly全域ではない。既存の同型無条件定理が見つかれば固定位置・型を出して再利用し、不必要な再証明をしない。


## 数学・前提の供給元

### paper/Integrated/Early/EARLY.md

```markdown
# Master row 1: short third axis, diagonal, and the four initial gaps

**Theorem (integration of the frozen inputs below).** Let
\(4\le a\le b<c<(a-1)(b-1)\), \(L=a+b-2\), \(R=\lceil abc/(L+c)\rceil\).
If \(c\le L+4\), the differential of rank-one addition at a suitable list of \(R\) marks is onto over \(\mathbb C\). The marks can be chosen with all coordinates in \(\{0,\ldots,2abc\}\) **before** the target tensor is specified. The strict upper endpoint is retained throughout. No rank bound for general \(c>L+4\) is used.

The source is the frozen [complete integration](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/PROOF.md) §§1–2, with the theorem interfaces below. File paths in the tables are relative to Friedland/Workstreams/RECT-H3, at the stated commit; companion replay files are in the same directory. The prior [row-1 geometric audit](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-ActualSeams/Early/AUDIT.md) explicitly lifts normalized first-order finite-field matrices. This note uses—not re-proves—every full theorem invoked below.

## 1. Exact dispatch

Set \(d=c-L\). The six conditions \(d<0\), \(d=0\), \(d=1,2,3,4\) are disjoint and exhaustive in this row. Always check strict admissibility *before* assigning a row.

| \(d\) | Frozen theorem actually invoked | Scope and mathematical output |
|---|---|---|
| \(<0\) | 1143b1e84bb5064a036af022f064d35b68c583e2, 2026-12-16/complete-short-axis-and-unbounded-ratio-three/PROOF.md, “Short third axis: complete” | All \(4\le a\le b<c<L\), exactly \(R\) full tangents. The large-ratio theorem in the same file is not used. |
| \(0\) | 406860f29b06ae98dba887dbedf753496ea0803d, 2026-12-15/diagonal-threshold-and-larger-defect-free-band/BOUNDARY.md | Exactly \(R=\lceil ab/2\rceil\) marks, including odd \(a,b\). |
| \(1\) | 86a6ee8426471beec4089b22aa4eda229bd8e4aa, 2026-12-16/first-gap-and-widthfree-third/FIRST_GAP.md §§1–5 | Full pivot and actual ordinary overflow, analytic and exact bounded exits. The separately named width-free THIRD is not used. |
| \(2\) | 6ca201c9358e479bda99f089e3dc1501e9db60e8, 2026-12-16/second-gap-and-donor-packing-limits/SECOND_GAP.md §§1–4 | Pure ladders, parity transport, and exact finite complement at \(c=L+2\). Not the different \(E\le2b\) theorem. |
| \(3\) | 141001c10a68f0a6627a01fb447b7a6a893048dd, 2026-12-16/balanced-hessian-and-third-gap/THIRD_GAP.md §§1–4 | Actual packet extension and multi-class transport; 607 verified packet allocations and 8 joint residual matrices in the finite complement. Not the width-free \(E\le3b\) theorem. |
| \(4\) | 43bae3607abe7242e4c23cc53e7fd4f7fe8072a9, 2026-12-16/eleven-hundred-and-fourth-gap/FOURTH_GAP.md §§1–3 | Three-class exact rounding, sparse-class repair by a different owner word, and exact finite complement. Uses THIRD_GAP §§1–2 as lemmas, not the full-span conclusion at \(c=L+3\). |

The small-first-axis exits inside these four gap theorems use *older pinned individual results*, even if the master proof puts \(a\le12\) after its early row. In particular FIRST_GAP points to the a=4–6 closure rooted at 770ee67351d44ac9d36489d8f7579c205863e9e1 (and small-axis gap replay); the later three use the older a=4–8 archives. They do not invoke this master row or a theorem whose hypotheses include membership in the later master row. Reading the newer assembly in reverse is not a license to create a circular dependency.

## 2. Short-axis subdispatch and why width propagation is exact

The 1143b1e integrator applies the following first-axis bands:

| \(a\) | Frozen input |
|---|---|
| 4–10 | 7b3cb38197821eb350e5b4a026cf849e086df344, 2026-12-15/short-third-two-width-repair-and-seed-atlas/ATLAS_4_TO_10.md (G59). |
| 11–13 | 1c6ab03b347ad8dcd8556169a70df77d871b1388, 2026-12-15/short-axis-breakpoints-and-first-layer-lanes/ATLAS_11_12.md and ATLAS_13.md (G60). |
| 14–62 | 1143b1e84bb5064a036af022f064d35b68c583e2, SHORT_PACKET_31_62.md, SMALL_Y_BASES.md and TWO_EXCESS_BASES.md. The last two cover exactly 13+2 unselected starts, not endpoints guessed from samples. |
| 63–580 | Same 1143b1e pin, SHORT_63_PLUS.md, which also covers an overlap through \(a=1017\). |
| \(\ge581\) | ae6d81d131ddc15f96c2f788901e16af08bb476f, 2026-12-15/linear-width-and-upper-color-second-layer/SHORT_LINEAR.md and its exact bridge files SEED_BRIDGE.md, SEED_581.md. |

For fixed \(a,\kappa=c-b\in\{1,\ldots,a-3\}\) and parity of \(b\), put
\[
 D_s=a-2-\kappa,\quad J=a+\kappa-2,\quad S=ab-2R.
\]
We have \(L+c=2b+J\). Thus \(S\) is the greatest integer with parity \(ab\) not exceeding \(abD_s/(2b+J)\). This bound is strictly increasing in \(b\) and has limit \(aD_s/2\), never reached. For a candidate positive \(S<aD_s/2\), its first possible width is the least integer of the given parity at least \(SJ/(aD_s-2S)\) and at least the first admissible width; values with empty plateaux simply produce no new actual start. The same rule with immediate passage applies for \(S\le0\). Since a positive denominator in this expression is an integer, all starts occur by the maximum of the first admissible width and \(aD_sJ/2+2\). This bound does not assert that all listed integers occur: the scan retains exactly the changes of \(S\).

On a plateau, passing from \(b\) to \(b+2\) also passes from \(c\) to \(c+2\) and \(R\) to \(R+a\). The fixed literal G59 width-lift theorem, not constancy of rank of a tested matrix, gives span at the new width from the relevant plateau start. No lift crosses a jump of \(S\) and no later-width seed is used backwards across an unproved plateau start. This is **not** the master lemma projecting the third factor at fixed \(R\).

The first-order G59 bridge is worth making explicit. Over \(\mathbb F_{1009}\), the original tangent matrix has an exact radial contribution. With perturbation \(z_i=e_{g(i)}+\varepsilon\zeta_i\), its quotient transposed is \(A_0+\varepsilon A_1\). Let \(B\) and \(K\) be full right-kernel and left-kernel bases at \(A_0\). The computed compressed map is \(KA_1B\). In bases with an invertible pivot block of \(A_0\), the residual Schur block is \(\varepsilon KA_1B+O(\varepsilon^2)\). A full-column-rank compressed map gives a nonzero leading coefficient in a suitable maximal minor; reinstating the exact radial contribution proves a nonzero maximal minor of the original uncompressed tangent map over \(\mathbb F_{1009}(\varepsilon)\). Lift the polynomial coefficients of the **literal** tangent minors to integers, not arbitrary row-reduced nullspaces. Neither a successful numerical rank tolerance nor a specialization of \(\varepsilon\) in the finite field is assumed. The audit independently replayed 10 of 39 first-order starts and checked the full 39-key catalogue; remaining archived records are inputs, not claimed recomputed.

## 3. Boundary and exact positive-gap certificates

At \(c=L\), if one of the first factors has even dimension \(2K\), choose the other first factor as sliced axis \(A_s\) and the unsliced factors as \(B_s=2K,\ C_s=L\). Here \(A_s\ge4\), \(B_s,C_s\ge2K\), \(K\ge2\), and \(R=A_sK\). In sliced-matching case 2 the exact budget is
\[
 R+K(B_s+C_s-2)=K(A_s+B_s+C_s-2)=2KL=B_sC_s.
\]
Thus it meets the hypotheses with zero extra arms. This also allows \(a=b\) even. For odd \(a,b\), BOUNDARY writes \(a=2u+1,\ b=2v+1,\ t=(ab-1)/2\). It proves span with \(t\) full tangents and just the third arm of one last mark, except two finite cases; enlarging that arm to its full tangent preserves span and gives \(R=t+1\). Its 2D block evaluated lines span their individual \(Z_j^\perp\); the 3D block contributes the injective image \(H\) of codimension \(g=v-1\). Outside the two exceptions the \(Z_j^\perp\) jointly span \(C^*\). Symmetry and submodularity of generic ranks of their images in \(C^*/H\) give each subset at least its cardinality, so independent representatives exist; multilinearity permits actual attainable evaluations. This argument uses the same original marks, not genericity in unrelated fibres. The cases \((5,5,8),(7,7,12)\) use pinned literal full tangent certificates over \(\mathbb F_{1009}\).

For the positive gaps, a certified integer packet allocation verifies hypotheses of the frozen **geometric** sufficient germ: actual leading full-pivot rows, two-arm differences, true overflow dependencies when charged, and slot-load receiver rank on a common open factor family. Thus an arithmetic count alone is not a proof. The finite *joint* quotient exits are separate:

| Gap | Frozen finite selector | Final reduced joint-rank inputs |
|---|---|---|
| 1 | first_gap.py, first_gap_packets.json | first_gap_residual.py: exactly \((12,14),(19,20),(20,20)\), with \(c=L+1\). |
| 2 | second_gap.py, second_gap_packets.json | second_gap_residual.py: \((a,b,c)=(11,17,28)\). |
| 3 | third_gap.py and packet replay | third_gap_residual.py: exactly \((9,9),(10,10),(11,16),(12,12),(12,14),(19,22),(20,20),(24,24)\), with \(c=L+3\). |
| 4 | fourth_gap.py and packet replay | fourth_gap_residual.py: exactly \((12,36),(15,19),(17,27),(19,23)\), with \(c=L+4\). |

These charts invert actual nonzero pivots, compute ordinary relations and kernels in maximal-rank charts, and verify full rank of a reduced joint matrix. Unit denominators mod 1009 prove that the same rational chart and its required determinant remain nonzero in characteristic zero. Reverse the actual row limits to obtain span in the genuine factor family. No rank-constancy claim about unverified lifts of arbitrary kernel bases is needed. The selectors and fixed logs are theorem inputs here; none are claimed re-run by this assembly. In particular neither 7,995 arithmetic third-gap transport entries nor their donor-mask alternatives are 7,995 ambient tensor-rank evaluations.

## 4. From genuine span to the official degree and quantifier order

In the standard basis the actual map on velocities at marks \(x_t,y_t,z_t\) is
\[
 (u,v,w)\longmapsto\sum_{t=1}^{R}
 (u_t\otimes y_t\otimes z_t+x_t\otimes v_t\otimes z_t+x_t\otimes y_t\otimes w_t).
\]
Its image is precisely the indicated sum of affine tangents (or contains the spanning collection if a construction used extra single arms). The frozen branches give a nonzero \(abc\)-square minor of this literal matrix as a polynomial in its marks; at any complex full-rank witness pick a nonzero minor. Entries have degree 2 with integer coefficients, so the total degree is at most \(2abc\), hence each separate variable has degree at most \(2abc\). A nonzero polynomial of that multidegree cannot vanish everywhere on the product of \(2abc+1\) distinct scalar values in each variable: write in one variable and apply the root bound to its coefficients inductively. Choose a nonvanishing grid point on \(\{0,\ldots,2abc\}\), equivalently coordinates in Fin \((2abc+1)\), once and for all. Surjectivity at that point then yields complex velocities for **every** target tensor. This proves the stated early-row result with the frozen inputs. There is no claim of a self-contained rederivation of those inputs, Lean verification, or official acceptance. No upper-equality proof is needed.
```

## ひな型
```lean
import EarlyActualEndpoint
-- theorem second_gap_11_17_28_grid :
--   RectangularH3.GridSpan 11 17 28 (RectangularH3.expected 11 17 28) := by
--   同じ物理列の整数化、残差→実接写像、格子出口の順。
```
この固定例では 97。有限体残差63×61のrank61は確認済み。元の実列への復元および狭域・全域は別。
## 入力・検証の資料

### EARLY-OUTER/evidence-run/second_gap_residual.py

```python
#!/usr/bin/env python3
"""Second-gap genuine normalized overflow and ordinary cokernel ranks over F_1009."""
import os
for k in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[k]='1'
import numpy as np
import hashlib
from random import Random
p=1009

def rightnull(H):
    # Return a full basis as columns with bottom block the identity, on one fixed chart.
    h,w=H.shape
    assert h<=w
    H=H.copy()%p
    for i in range(h):
        z=np.flatnonzero(H[i:,i])
        assert z.size
        k=i+int(z[0])
        H[[i,k]]=H[[k,i]]
        H[i]=H[i]*pow(int(H[i,i]),-1,p)%p
        # Pivot column operations to clear all other rows.
        f=H[:,i].copy();f[i]=0
        H=(H-f[:,None]*H[i:i+1])%p
    assert np.array_equal(H[:,:h],np.eye(h,dtype=np.int64))
    return np.vstack(((-H[:,h:])%p,np.eye(w-h,dtype=np.int64)))

def rightinv(A):
    h,w=A.shape
    X=rightnull(np.hstack((A[:,:h],-np.eye(h,dtype=np.int64))))[:h]
    B=np.vstack((X,np.zeros((w-h,h),dtype=np.int64)))
    assert np.array_equal(A@B%p,np.eye(h,dtype=np.int64))
    return B

def witness(a,b,t,seed=7):
    L=a+b-2;c=L+t;R=(a*b*c+c+L-1)//(c+L)
    M=[(i+1)*R//a-i*R//a for i in range(a)]
    K=[b-m for m in M]
    d=[M[i]-K[(i+1)%a] for i in range(a)]
    e=[c-M[i]-M[i-1] for i in range(a)]
    assert min(K)>0 and min(d)>=0 and min(e)>0
    rng=Random(seed)
    def rand(h,w):
        return np.array([rng.randrange(p) for _ in range(h*w)],dtype=np.int64).reshape(h,w)
    B=[rand(k,m) for k,m in zip(K,M)]
    Y=[np.vstack((np.eye(m,dtype=np.int64),u)) for m,u in zip(M,B)]
    P=[np.hstack((-u,np.eye(k,dtype=np.int64)))%p for k,u in zip(K,B)]
    Z=[rand(c,m) for m in M]
    Q=[rightnull(np.hstack((Z[g],Z[g-1])).T).T for g in range(a)]
    V=[rand(a,m) for m in M]
    residual=[];surplus=[];base=0
    for g in range(a):
        H=np.hstack((Z[g],Z[g-1]))
        C=rightinv(H.T).T[M[g]:]
        src=[j for j in range(a) if j not in (g,(g-1)%a)]
        T=P[g]@np.hstack([Y[j] for j in src])%p
        X=np.hstack([Z[j] for j in src])
        XR=Q[g]@X%p
        O=(T.T[:,:,None]*XR.T[:,None,:]).reshape(T.shape[1],-1)%p
        r,s=O.shape
        base+=min(r,s)
        residual.append(rightnull(O) if r<s else np.zeros((s,0),dtype=np.int64))
        lam=rightnull(O.T) if r>=s else np.zeros((r,0),dtype=np.int64)
        assert not np.any(O@residual[-1]%p) and not np.any(lam.T@O%p)
        # For every relation lambda obtain its K_g by M_{g-1} full coefficient array.
        coef=C@X%p
        surplus.append([((T*v[None,:])@coef.T)%p for v in lam.T])
    width=sum(H.shape[1] for H in residual)
    height=sum(m*j for m,j in zip(M,d))+sum(map(len,surplus))
    assert height-width==R*(L+c)-a*b*c and width>0
    A=np.zeros((height,width),dtype=np.int64)
    row=0
    for h,m in enumerate(M):
        f=(h+1)%a
        F=P[f]@Y[h]%p
        D=rightinv(F)
        W=rightnull(F).T
        assert W.shape==(d[h],m) and not np.any(F@W.T%p)
        assert all(F[:,i].any() for i in range(m))
        lifts=[D@C%p for C in surplus[f]]
        hidden=row+d[h]*m
        off=0
        for g in range(a):
            H=residual[g]
            stop=off+H.shape[1]
            if g not in (h,f) and stop>off:
                T=P[g]@Y[h]%p
                X=Q[g]@Z[h]%p
                for i in range(m):
                    v=V[h][g]
                    slope=np.array([(int(v[j])-int(v[i]))*pow(j-i,-1,p)%p if i!=j else 0
                                    for j in range(m)],dtype=np.int64)
                    B=((T.T*slope[:,None])[:,:,None]*X[:,i][None,None,:]).reshape(m,-1)%p
                    U=B@H%p
                    J=slice(off,stop)
                    A[row+i*d[h]:row+(i+1)*d[h],J]=W@U%p
                    for k,G in enumerate(lifts):A[hidden+k,J]-=G[:,i]@U
            off=stop
        row=hidden+len(lifts)
    A%=p
    assert row==height and off==width
    assert rightnull(A.T).shape==(height,height-width)
    digest=hashlib.sha256(A.astype('<u2').tobytes()).hexdigest()
    print('overflow',a,b,c,'R',R,'M',M,'seed',seed,'base',base,'rows',height,
          'rank',width,'SHA256-u16le',digest)

if __name__=='__main__':witness(11,17,2)
```

## 検証と提出範囲
既存の研究用定義は変更しない。新規証明に sorry/admit/axiom/native_decide を使わず、独立チェックで許す公理は propext / Classical.choice / Quot.sound のみ。証明書生成や診断用外部計算は可だが、Lean の入力や当該計算結果を仮定にしない。既合格の依存を再実装しない。対象定理に `#print axioms` を付ける。第4版、担当と容量ゲート、公開研究ブランチの方針は維持。公式提出はしない。

復元する場合、同梱の manifest、toolchain とLake設定を配置してから以下を実行。下の順序一覧を BUILD-ORDER.txt とする。自分の新規ファイルは VendorUnit.lean として入力し、必要に応じてモジュール名を合わせる。Gemini がコード案を出すだけならコードブロックを読み、外部リポジトリを開く必要はない。

```bash
lake exe cache get
bash replay-capsule.sh BUILD-ORDER.txt VendorUnit
```

### lean-toolchain

```text
leanprover/lean4:v4.33.1
```

### lakefile.toml

```toml
name = "research_verification"
version = "0.1.0"
defaultTargets = ["ResearchVerification"]

[leanOptions]
autoImplicit = false

[[require]]
name = "formal_conjectures"
git = "https://github.com/google-deepmind/formal-conjectures"
rev = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"

[[lean_lib]]
name = "ResearchVerification"
```

### lake-manifest.json

```json
{
  "version": "1.2.0",
  "packagesDir": ".lake/packages",
  "packages": [
    {
      "url": "https://github.com/google-deepmind/formal-conjectures",
      "type": "git",
      "subDir": null,
      "scope": "",
      "rev": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
      "name": "formal_conjectures",
      "manifestFile": "lake-manifest.json",
      "inputRev": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
      "inherited": false,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/mathlib4",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "0df444a360eaa60ab8c11dca51a86af692955474",
      "name": "mathlib",
      "manifestFile": "lake-manifest.json",
      "inputRev": "v4.33.1",
      "inherited": true,
      "configFile": "lakefile.lean"
    },
    {
      "url": "https://github.com/leanprover-community/plausible",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
      "name": "plausible",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/LeanSearchClient",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
      "name": "LeanSearchClient",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/import-graph",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "16f02aa7642864af59f1ff0e384a015994db9118",
      "name": "importGraph",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/ProofWidgets4",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
      "name": "proofwidgets",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.lean"
    },
    {
      "url": "https://github.com/leanprover-community/aesop",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
      "name": "aesop",
      "manifestFile": "lake-manifest.json",
      "inputRev": "master",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/quote4",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "92c15be17b7caf78c2ad767ec40f89052d908d81",
      "name": "Qq",
      "manifestFile": "lake-manifest.json",
      "inputRev": "master",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/batteries",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
      "name": "batteries",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover/lean4-cli",
      "type": "git",
      "subDir": null,
      "scope": "leanprover",
      "rev": "6130a47896ce867c6a4a55373441e59e565bad0f",
      "name": "Cli",
      "manifestFile": "lake-manifest.json",
      "inputRev": "v4.33.0",
      "inherited": true,
      "configFile": "lakefile.toml"
    }
  ],
  "name": "research_verification",
  "lakeDir": ".lake",
  "fixedToolchain": false
}
```

### replay-capsule.sh

```bash
#!/usr/bin/env bash
# Usage: from one capsule directory, after installing the pinned Lean and lake dependencies:
#   bash ../replay-capsule.sh [BUILD-ORDER.txt]
#   bash ../replay-capsule.sh BUILD-ORDER.txt VendorUnit
# Never launch concurrent jobs against the same checkout or proof cache.
set -euo pipefail
order=${1:-BUILD-ORDER.txt}
cap=$(pwd -P)
mkdir -p obj logs
command -v lake >/dev/null
lake env lean --version
lake env bash -c '
  set -euo pipefail
  c=$1; order=$2; shift 2
  export LEAN_PATH="$c/obj:${LEAN_PATH:-}"
  check_module () {
    local m=$1 file="${1//.//}"
    [[ "$m" =~ ^[A-Za-z0-9_.]+$ ]]
    mkdir -p "$(dirname "$c/obj/$file.olean")"
    timeout 180 lean -j1 -M3350 -DwarningAsError=true       -R "$c/src" -o "$c/obj/$file.olean" "$c/src/$file.lean"       >"$c/logs/$m.strict.log" 2>&1 || { cat "$c/logs/$m.strict.log"; return 1; }
    ! grep -Eq "sorryAx|Lean.ofReduceBool" "$c/logs/$m.strict.log"
    timeout 180 leanchecker -v "$m" >"$c/logs/$m.kernel.log" 2>&1 ||
      { cat "$c/logs/$m.kernel.log"; return 1; }
    sha256sum "$c/src/$file.lean" "$c/obj/$file.olean" >"$c/logs/$m.pins"
    printf "strict + kernel: %s\n" "$m"
  }
  while IFS= read -r m; do
    [ -z "$m" ] || check_module "$m"
  done <"$order"
  for m in "$@"; do check_module "$m"; done
' _ "$cap" "$order" "${@:2}"
```


## 復元する既存Leanソース（全文）

非パッケージ依存を下記の順に復元します。Mathlib と依存パッケージは下の固定 Lake 環境を使用。

```text
ContactOpen
SliceOpen
MatchingSliceLocal104
PacketLimit
PacketRows
PacketTransfer
Coverage
GridBase
Target
PacketTarget
MatchingSliceGeometry104
Plateau
OfficialCore107
EarlyDiagonal127
EarlyActualEndpoint
```

### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/ContactOpen.lean

モジュール: `ContactOpen`。復元先: `src/ContactOpen.lean`。SHA-256: `1bc2b7ce7f32e206fdc981606bbd3c2d1e818f63813610ab370b8b4c815a0cf6`。

```lean
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic

/-!
# Shared parameters, not independent specializations

A certificate for a principal open is a nonzero polynomial forcing a condition
wherever it does not vanish.  The parameters are shared; a test may have its
own output and input types and need not have the same witness as another.
-/

namespace RectangularH3.Contact

open MvPolynomial

variable {σ K : Type*} [Field K]

/-- A sufficient principal open on affine parameter space. -/
def Generic (P : (σ → K) → Prop) : Prop :=
  ∃ f : MvPolynomial σ K, f ≠ 0 ∧ ∀ x : σ → K, eval x f ≠ 0 → P x

theorem Generic.mono {P Q : (σ → K) → Prop} (h : Generic P) (f : ∀ x, P x → Q x) :
    Generic Q := by
  obtain ⟨p, hp, hw⟩ := h
  exact ⟨p, hp, fun x hx => f x (hw x hx)⟩

theorem Generic.and {P Q : (σ → K) → Prop} (h : Generic P) (g : Generic Q) :
    Generic (fun x => P x ∧ Q x) := by
  obtain ⟨p, hp, hw⟩ := h
  obtain ⟨q, hq, hz⟩ := g
  refine ⟨p*q, mul_ne_zero hp hq, ?_⟩
  intro x hx
  rw [map_mul] at hx
  exact ⟨hw x (left_ne_zero_of_mul hx), hz x (right_ne_zero_of_mul hx)⟩

theorem Generic.nonempty [Infinite K] {P : (σ → K) → Prop} (h : Generic P) :
    ∃ x, P x := by
  obtain ⟨p,hp,hg⟩ := h
  by_contra hn
  apply hp
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  by_contra hne
  exact hn ⟨x,hg x hne⟩

theorem generic_forall {T : Type*} [Fintype T] {P : T → (σ → K) → Prop}
    (h : ∀ t, Generic (P t)) :
    Generic (fun x => ∀ t, P t x) := by
  classical
  unfold Generic at h
  choose f hf hw using h
  refine ⟨∏ t, f t, Finset.prod_ne_zero_iff.mpr (fun t _ => hf t), ?_⟩
  intro x hx t
  rw [map_prod] at hx
  exact hw t x (Finset.prod_ne_zero_iff.mp hx t (Finset.mem_univ _))

/-- A single full-row-rank witness produces a sufficient principal open.
The determinant is never calculated: a fixed right inverse at the witness
gives a square test on this one block. -/
theorem generic_surjective {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial σ K))
    (h : ∃ x : σ → K, Function.Surjective (M.map (eval x)).mulVec) :
    Generic (fun x : σ → K => Function.Surjective (M.map (eval x)).mulVec) := by
  classical
  obtain ⟨x₀,h₀⟩ := h
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let L := M * B.map (C : K →+* MvPolynomial σ K)
  have hs (x : σ → K) : eval x L.det = (M.map (eval x)*B).det := by
    have hb : (B.map (C : K →+* MvPolynomial σ K)).map (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show L = _ from rfl, Matrix.map_mul, hb]
  have h₁ : eval x₀ L.det = 1 := by rw [hs,hB,Matrix.det_one]
  have hn : L.det ≠ 0 := by intro h; rw [h,map_zero] at h₁; exact zero_ne_one h₁
  refine ⟨L.det,hn,?_⟩
  intro x hx
  rw [hs] at hx
  have hsur : Function.Surjective (M.map (eval x)*B).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
  intro y
  obtain ⟨u,hu⟩ := hsur y
  exact ⟨B.mulVec u, (Matrix.mulVec_mulVec _ _ _).trans hu⟩

/-- Full-rank certificates for finitely many varying-size blocks on a
common parameter space can be witnessed at a single parameter list. -/
theorem simultaneous_surjective {σ T : Type*} [Fintype T] {I J : T → Type*}
    [∀ t, Fintype (I t)] [∀ t, Fintype (J t)]
    (M : ∀ t, Matrix (I t) (J t) (MvPolynomial σ ℂ))
    (h : ∀ t, ∃ x : σ → ℂ, Function.Surjective ((M t).map (eval x)).mulVec) :
    ∃ x : σ → ℂ, ∀ t, Function.Surjective ((M t).map (eval x)).mulVec := by
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  exact (generic_forall (fun t => generic_surjective (M t) (h t))).nonempty

#print axioms simultaneous_surjective

end RectangularH3.Contact
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/SliceOpen.lean

モジュール: `SliceOpen`。復元先: `src/SliceOpen.lean`。SHA-256: `d1ac84fa2c3c54295cce97118e67fcba12e18e6e384b49ce504ecb574a72b201`。

```lean
import ContactOpen

/-!
# Genuine two-arm slices plus common third-arm products

At a fixed third-coordinate slice, `owner` indexes t distinguished labels.
Their pair tangents are available in this slice, while all r original pair
products are available through third-arm variations. For one slice we
exhibit a coordinate specialization. All slices subsequently use one
shared list of factors, not the separately specialized lists.
-/

namespace RectangularH3.Boundary
open MvPolynomial

abbrev PairVar (a b r : ℕ) := Fin r × (Fin a ⊕ Fin b)
abbrev SliceCol (a b r t : ℕ) := (Fin t × (Fin a ⊕ Fin b)) ⊕ Fin r

variable {a b r t : ℕ}

noncomputable def sliceMatrix (a b : ℕ) (owner : Fin t ↪ Fin r) :
    Matrix (Fin a × Fin b) (SliceCol a b r t) (MvPolynomial (PairVar a b r) ℂ) :=
  fun (i,j) s => match s with
    | .inl (d,.inl u) => if i = u then X (owner d, .inr j) else 0
    | .inl (d,.inr v) => if j = v then X (owner d, .inl i) else 0
    | .inr p => X (p, .inl i) * X (p, .inr j)

/-- This criterion does not construct a determinant or run elimination. -/
theorem surjective_of_coordinate_columns {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (M : Matrix I J ℂ)
    (h : ∀ v, ∃ u, ∀ w, M w u = if w = v then 1 else 0) :
    Function.Surjective M.mulVec := by
  classical
  choose u hu using h
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  let B : Matrix J I ℂ := fun j i => if j = u i then 1 else 0
  refine ⟨B, ?_⟩
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa only [B, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    using hu k i

private theorem two_arms_identity {I J : Type*} [DecidableEq I] [DecidableEq J]
    (i u : I) (j v : J) :
    (if i = u then (if j = v then (1 : ℂ) else 0) else 0) =
      if (i,j) = (u,v) then 1 else 0 := by
  by_cases hi : i = u <;> by_cases hj : j = v <;> simp [hi,hj]

/-- The exact cost of this coordinate specialization is just one label
per uncovered cell, disjoint from the owners of the two-arm crosses. -/
theorem one_slice (owner : Fin t ↪ Fin r) (ha : t ≤ a) (hb : t ≤ b)
    (hn : (a - t) * (b - t) ≤ r - t) :
    ∃ x : PairVar a b r → ℂ,
      Function.Surjective ((sliceMatrix a b owner).map (eval x)).mulVec := by
  classical
  let ia : Fin t ↪ Fin a := Fin.castLEEmb ha
  let ib : Fin t ↪ Fin b := Fin.castLEEmb hb
  let U : Set (Fin a) := (Set.range ia)ᶜ
  let V : Set (Fin b) := (Set.range ib)ᶜ
  let W : Set (Fin r) := (Set.range owner)ᶜ
  have hcard : Fintype.card (U × V) ≤ Fintype.card W := by
    simpa only [U,V,W,Fintype.card_prod,Fintype.card_compl_set,Fintype.card_range,
      Fintype.card_fin] using hn
  obtain ⟨e⟩ : Nonempty ((U × V) ↪ W) := Function.Embedding.nonempty_of_card_le hcard
  let normal : U × V ↪ Fin r := e.trans (Function.Embedding.subtype (· ∈ W))
  have hnfree (s : U × V) : normal s ∉ Set.range owner := (e s).property
  let δ (u : Fin a) (v : Fin b) (p : Fin a ⊕ Fin b) : ℂ :=
    p.elim (fun i => if i = u then 1 else 0) (fun j => if j = v then 1 else 0)
  let g : Fin r → (Fin a ⊕ Fin b) → ℂ :=
    Function.extend normal (fun s => δ s.1.val s.2.val) (fun _ _ => 0)
  let z : Fin r → (Fin a ⊕ Fin b) → ℂ :=
    Function.extend owner (fun d => δ (ia d) (ib d)) g
  have ho (d : Fin t) : z (owner d) = δ (ia d) (ib d) :=
    owner.injective.extend_apply _ _ _
  have hnorm (s : U × V) : z (normal s) = δ s.1.val s.2.val := by
    unfold z
    rw [Function.extend_apply' _ _ _ (hnfree s)]
    exact normal.injective.extend_apply _ _ _
  let vals : PairVar a b r → ℂ := fun (q,s) => z q s
  refine ⟨vals, surjective_of_coordinate_columns _ ?_⟩
  rintro ⟨u,v⟩
  by_cases hu : u ∈ Set.range ia
  · obtain ⟨d,rfl⟩ := hu
    refine ⟨.inl (d,.inr v), ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply, sliceMatrix, apply_ite, eval_X, map_zero, vals, ho, δ,
      Sum.elim_inl]
    by_cases hi : i = ia d <;> by_cases hj : j = v <;> simp [hi,hj]
  by_cases hv : v ∈ Set.range ib
  · obtain ⟨d,rfl⟩ := hv
    refine ⟨.inl (d,.inl u), ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply, sliceMatrix, apply_ite, eval_X, map_zero, vals, ho, δ,
      Sum.elim_inr]
    by_cases hi : i = u <;> by_cases hj : j = ib d <;> simp [hi,hj]
  let s : U × V := (⟨u,hu⟩,⟨v,hv⟩)
  refine ⟨.inr (normal s), ?_⟩
  rintro ⟨i,j⟩
  simp only [Matrix.map_apply, sliceMatrix, map_mul, eval_X, vals, hnorm, δ, Sum.elim_inl,
    Sum.elim_inr]
  change (if i = u then (1 : ℂ) else 0) * (if j = v then 1 else 0) = _
  rw [ite_mul,one_mul,zero_mul]
  exact two_arms_identity i u j v

/-- The marked point coordinates are shared by the entire family. -/
theorem shared_slices {c : ℕ} (owner : Fin c → (Fin t ↪ Fin r))
    (ha : t ≤ a) (hb : t ≤ b) (hn : (a-t)*(b-t) ≤ r-t) :
    ∃ x : PairVar a b r → ℂ, ∀ k : Fin c,
      Function.Surjective ((sliceMatrix a b (owner k)).map (eval x)).mulVec := by
  apply Contact.simultaneous_surjective (I := fun _ : Fin c => Fin a × Fin b)
    (J := fun _ => SliceCol a b r t) (fun k => sliceMatrix a b (owner k))
  exact fun k => one_slice (owner k) ha hb hn

#print axioms one_slice
#print axioms shared_slices

end RectangularH3.Boundary
```


### Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave104/Canonical/MatchingSliceLocal104.lean

モジュール: `MatchingSliceLocal104`。復元先: `src/MatchingSliceLocal104.lean`。SHA-256: `6f42ed1b24a9f51f27026db75a800e3bfbd8ee9c0cd2a34abbb0b700a5d52709`。

```lean
import SliceOpen
import Mathlib.Tactic.Ring

namespace RectangularH3.Boundary
open MvPolynomial

abbrev MatchSliceCol104 (a b r t : ℕ) := SliceCol a b r t ⊕ (Fin t × Fin t)

variable {a b r t : ℕ}

noncomputable def matchSliceMatrix104 (own donor : Fin t ↪ Fin r) :
    Matrix (Fin a × Fin b) (MatchSliceCol104 a b r t) (MvPolynomial (PairVar a b r) ℂ) :=
  fun (i,j) k => match k with
    | .inl u => sliceMatrix a b own (i,j) u
    | .inr (p,q) => X (donor p, .inl i) * X (donor q, .inr j)

/-- A receiving slice gets the complete matched donor rectangle and the
original radial columns; a coordinate specialization covers the exact complement. -/
theorem one_matching_slice104 (own donor : Fin t ↪ Fin r)
    (hdisj : ∀ i j, own i ≠ donor j) (ha : 2*t≤a) (hb : 2*t≤b)
    (hN : (a-t)*(b-t)-t*t ≤ r-2*t) :
    ∃ x : PairVar a b r → ℂ,
      Function.Surjective ((matchSliceMatrix104 own donor).map (eval x)).mulVec := by
  classical
  let ia : Fin t ↪ Fin a := Fin.castLEEmb (by omega)
  let ib : Fin t ↪ Fin b := Fin.castLEEmb (by omega)
  let U : Set (Fin a) := (Set.range ia)ᶜ
  let V : Set (Fin b) := (Set.range ib)ᶜ
  let ja : Fin t ↪ U := ⟨fun p => ⟨⟨t+p.val,by omega⟩,by
    rintro ⟨q,hq⟩
    have hp := congrArg Fin.val hq
    change q.val=t+p.val at hp
    omega⟩,fun p q h => Fin.ext (by
      have hh := congrArg (fun v : U => v.val.val) h
      change t+p.val=t+q.val at hh
      omega)⟩
  let jb : Fin t ↪ V := ⟨fun p => ⟨⟨t+p.val,by omega⟩,by
    rintro ⟨q,hq⟩
    have hp := congrArg Fin.val hq
    change q.val=t+p.val at hp
    omega⟩,fun p q h => Fin.ext (by
      have hh := congrArg (fun v : V => v.val.val) h
      change t+p.val=t+q.val at hh
      omega)⟩
  let cross : Fin t × Fin t ↪ U × V := ja.prodMap jb
  let Z : Set (U × V) := (Set.range cross)ᶜ
  let mark : Fin t ⊕ Fin t ↪ Fin r := ⟨Sum.elim own donor,by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (own.injective h)
      | inr y => exact (hdisj x y h).elim
    | inr x =>
      cases y with
      | inl y => exact (hdisj y x h.symm).elim
      | inr y => exact congrArg Sum.inr (donor.injective h)⟩
  let W : Set (Fin r) := (Set.range mark)ᶜ
  have hcard : Fintype.card Z ≤ Fintype.card W := by
    simpa only [Z,W,U,V,Fintype.card_prod,Fintype.card_sum,Fintype.card_compl_set,
      Fintype.card_range,Fintype.card_fin, two_mul] using hN
  obtain ⟨e⟩ : Nonempty (Z ↪ W) := Function.Embedding.nonempty_of_card_le hcard
  let normal : Z ↪ Fin r := e.trans (Function.Embedding.subtype (· ∈ W))
  have hfree (s : Z) : normal s ∉ Set.range mark := (e s).property
  let δ (u : Fin a) (v : Fin b) (p : Fin a ⊕ Fin b) : ℂ :=
    p.elim (fun i => if i=u then 1 else 0) (fun j => if j=v then 1 else 0)
  let base : Fin r → (Fin a ⊕ Fin b) → ℂ := Function.extend normal
    (fun s => δ s.val.1.val s.val.2.val) (fun _ _ => 0)
  let z : Fin r → (Fin a ⊕ Fin b) → ℂ := Function.extend mark
    (Sum.elim (fun d => δ (ia d) (ib d)) (fun d => δ (ja d).val (jb d).val)) base
  have ho (d : Fin t) : z (own d)=δ (ia d) (ib d) := by
    exact mark.injective.extend_apply _ _ (.inl d)
  have hd (d : Fin t) : z (donor d)=δ (ja d).val (jb d).val := by
    exact mark.injective.extend_apply _ _ (.inr d)
  have hn (s : Z) : z (normal s)=δ s.val.1.val s.val.2.val := by
    unfold z
    rw [Function.extend_apply' _ _ _ (hfree s)]
    exact normal.injective.extend_apply _ _ _
  let vals : PairVar a b r → ℂ := fun (q,s) => z q s
  refine ⟨vals, surjective_of_coordinate_columns _ ?_⟩
  rintro ⟨u,v⟩
  by_cases hu : u ∈ Set.range ia
  · obtain ⟨d,rfl⟩ := hu
    refine ⟨.inl (.inl (d,.inr v)), ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,matchSliceMatrix104,sliceMatrix,apply_ite,eval_X,map_zero,vals,ho,δ,
      Sum.elim_inl]
    by_cases hi : i=ia d <;> by_cases hj : j=v <;> simp [hi,hj]
  by_cases hv : v ∈ Set.range ib
  · obtain ⟨d,rfl⟩ := hv
    refine ⟨.inl (.inl (d,.inl u)), ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,matchSliceMatrix104,sliceMatrix,apply_ite,eval_X,map_zero,vals,ho,δ,
      Sum.elim_inr]
    by_cases hi : i=u <;> by_cases hj : j=ib d <;> simp [hi,hj]
  let p : U × V := (⟨u,hu⟩,⟨v,hv⟩)
  by_cases hp : p ∈ Set.range cross
  · obtain ⟨⟨p₀,p₁⟩,h⟩ := hp
    have h₀ : (ja p₀).val=u := congrArg (fun s : U × V => s.1.val) h
    have h₁ : (jb p₁).val=v := congrArg (fun s : U × V => s.2.val) h
    refine ⟨.inr (p₀,p₁), ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,matchSliceMatrix104,map_mul,eval_X,vals,hd,δ,
      Sum.elim_inl,Sum.elim_inr,h₀,h₁]
    by_cases hi : i=u <;> by_cases hj : j=v <;> simp [hi,hj]
  let s : Z := ⟨p,hp⟩
  refine ⟨.inl (.inr (normal s)), ?_⟩
  rintro ⟨i,j⟩
  simp only [Matrix.map_apply,matchSliceMatrix104,sliceMatrix,map_mul,eval_X,vals,hn,δ,
    Sum.elim_inl,Sum.elim_inr]
  change (if i=u then (1:ℂ) else 0)*(if j=v then 1 else 0)=_
  by_cases hi : i=u <;> by_cases hj : j=v <;> simp [hi,hj]

theorem shared_matching_slices104 {c : ℕ}
    (own donor : Fin c → (Fin t ↪ Fin r)) (hdisj : ∀ k i j, own k i≠donor k j)
    (ha : 2*t≤a) (hb : 2*t≤b) (hN : (a-t)*(b-t)-t*t≤r-2*t) :
    ∃ x : PairVar a b r → ℂ, ∀ k : Fin c,
      Function.Surjective ((matchSliceMatrix104 (own k) (donor k)).map (eval x)).mulVec := by
  apply Contact.simultaneous_surjective (I := fun _ : Fin c => Fin a × Fin b)
    (J := fun _ : Fin c => MatchSliceCol104 a b r t) (fun k => matchSliceMatrix104 (own k) (donor k))
  exact fun k => one_matching_slice104 (own k) (donor k) (hdisj k) ha hb hN

#print axioms one_matching_slice104
#print axioms shared_matching_slices104
end RectangularH3.Boundary
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/PacketLimit.lean

モジュール: `PacketLimit`。復元先: `src/PacketLimit.lean`。SHA-256: `ca4b5d006334c599e3ac569f26e81cf9a32618cff471941e71d70efeb0285f0b`。

```lean
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic

/-!
# Common specialization of actual rows

A vector in `limitRows S` is the limit of a section which belongs to the
single family of spaces `S t` for all sufficiently small nonzero `t`.
Sections for different vectors may differ; the family may not. Crossing,
division and cancellation are carried out *before* taking each limit.
-/
namespace RectangularH3.Packet

open Filter Topology

noncomputable section

variable {I : Type*}

/-- No uniformity in the choice of section is built into this definition. -/
def limitRows (S : ℂ → Submodule ℂ (I → ℂ)) : Submodule ℂ (I → ℂ) where
  carrier := {v | ∃ f : ℂ → I → ℂ, Tendsto f (𝓝[≠] 0) (𝓝 v) ∧
                  ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t ∈ S t}
  zero_mem' := ⟨fun _ => 0, tendsto_const_nhds, Eventually.of_forall fun t => (S t).zero_mem⟩
  add_mem' := by
    rintro v w ⟨f,hf,hS⟩ ⟨g,hg,hT⟩
    refine ⟨fun t => f t + g t, hf.add hg, ?_⟩
    exact (hS.and hT).mono fun t h => (S t).add_mem h.1 h.2
  smul_mem' := by
    rintro c v ⟨f,hf,hS⟩
    exact ⟨fun t => c • f t, hf.const_smul c, hS.mono fun t h => (S t).smul_mem c h⟩

theorem punctured_ne_zero : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 :=
  self_mem_nhdsWithin

theorem punctured_tendsto : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

/-- A constant row (possibly obtained by singular rescaling) survives. -/
theorem constant_mem {S : ℂ → Submodule ℂ (I → ℂ)} {v : I → ℂ}
    (h : ∀ t : ℂ, t ≠ 0 → v ∈ S t) : v ∈ limitRows S :=
  ⟨fun _ => v, tendsto_const_nhds, punctured_ne_zero.mono h⟩

/-- The initial row of a pencil survives. -/
theorem leading_mem {S : ℂ → Submodule ℂ (I → ℂ)} {v w : I → ℂ}
    (h : ∀ t : ℂ, t ≠ 0 → v + t • w ∈ S t) : v ∈ limitRows S := by
  refine ⟨fun t => v + t • w, ?_, punctured_ne_zero.mono h⟩
  have h₀ : Tendsto (fun t : ℂ => v + t • w) (𝓝[≠] 0) (𝓝 (v + (0 : ℂ) • w)) :=
    tendsto_const_nhds.add (punctured_tendsto.smul tendsto_const_nhds)
  simpa only [zero_smul,add_zero] using h₀

/-- If the leading row can actually be removed, the next coefficient
survives; this is a division in the row space at nonzero t. -/
theorem cancellation_mem {S : ℂ → Submodule ℂ (I → ℂ)} {v w : I → ℂ}
    (h : ∀ t : ℂ, t ≠ 0 → v + t • w ∈ S t)
    (hbase : ∀ t : ℂ, t ≠ 0 → v ∈ S t) : w ∈ limitRows S := by
  refine constant_mem fun t ht => ?_
  have h₁ := (S t).sub_mem (h t ht) (hbase t ht)
  rw [add_sub_cancel_left] at h₁
  simpa only [inv_smul_smul₀ ht] using (S t).smul_mem t⁻¹ h₁

/-- Full rank lifts *simultaneously*. No generic-position axiom:
choose sections for the finitely many coordinate vectors, then their
matrix tends entrywise to the identity. -/
theorem eventually_top [Fintype I] {S : ℂ → Submodule ℂ (I → ℂ)}
    (h : limitRows S = ⊤) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S t = ⊤ := by
  classical
  have hcol (j : I) : (fun i => (1 : Matrix I I ℂ) i j) ∈ limitRows S := by
    rw [h]
    exact Submodule.mem_top
  unfold limitRows at hcol
  change ∀ j : I, ∃ f : ℂ → I → ℂ, Tendsto f (𝓝[≠] 0)
    (𝓝 (fun i => (1 : Matrix I I ℂ) i j)) ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t ∈ S t at hcol
  choose f hf hmem using hcol
  let M : ℂ → Matrix I I ℂ := fun t i j => f j t i
  have hdet : Tendsto (fun t => (M t).det) (𝓝[≠] (0 : ℂ))
      (𝓝 (1 : Matrix I I ℂ).det) := by
    simp_rw [Matrix.det_apply']
    refine tendsto_finsetSum _ fun σ _ => tendsto_const_nhds.mul ?_
    exact tendsto_finsetProd _ fun j _ => (tendsto_pi_nhds.mp (hf j)) (σ j)
  have hd := hdet.eventually_ne (by rw [Matrix.det_one]; exact one_ne_zero :
    (1 : Matrix I I ℂ).det ≠ 0)
  have hm : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ j : I, f j t ∈ S t := eventually_all.mpr hmem
  refine (hd.and hm).mono fun t ht => ?_
  have hsur : Function.Surjective (M t).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht.1))
  apply top_unique
  intro v _
  obtain ⟨u,rfl⟩ := hsur v
  have ee : (M t).mulVec u = ∑ j, u j • f j t := by
    funext i
    simp only [Matrix.mulVec_apply_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  rw [ee]
  exact (S t).sum_mem fun j _ => (S t).smul_mem _ (ht.2 j)

theorem exists_top [Fintype I] {S : ℂ → Submodule ℂ (I → ℂ)}
    (h : limitRows S = ⊤) : ∃ t : ℂ, t ≠ 0 ∧ S t = ⊤ :=
  (punctured_ne_zero.and (eventually_top h)).exists

end

#print axioms eventually_top
#print axioms cancellation_mem
#print axioms exists_top

end RectangularH3.Packet
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/PacketRows.lean

モジュール: `PacketRows`。復元先: `src/PacketRows.lean`。SHA-256: `693ad853c7a1bafdf6000c9577cd7945f2809cd433e8cf6e5f15fe16b981ee9a`。

```lean
import PacketLimit
import Mathlib.Tactic.Ring

/-!
# Actual affine tangent rows and the first radial limit

The third leg at j in the direction zᵢ minus the middle leg at i in
the direction yⱼ has the SAME crossed middle/third factors. This is
the cancellation responsible for the full-pivot mechanism.
-/

namespace RectangularH3.Packet

noncomputable section

abbrev Coords (n : ℕ) := Fin n → ℂ
abbrev ListOf (r n : ℕ) := Fin r → Coords n
abbrev Ambient (a b c : ℕ) := (Fin a × Fin b × Fin c) → ℂ

variable {a b c r : ℕ}

def box (x : Coords a) (y : Coords b) (z : Coords c) : Ambient a b c :=
  fun p => x p.1 * (y p.2.1 * z p.2.2)

theorem box_add (x x' : Coords a) (y : Coords b) (z : Coords c) :
    box (x + x') y z = box x y z + box x' y z := by
  funext p
  simp only [box, Pi.add_apply, add_mul]

theorem box_sub (x x' : Coords a) (y : Coords b) (z : Coords c) :
    box (x - x') y z = box x y z - box x' y z := by
  funext p
  simp only [box, Pi.sub_apply, sub_mul]

theorem box_smul (t : ℂ) (x : Coords a) (y : Coords b) (z : Coords c) :
    box (t • x) y z = t • box x y z := by
  funext p
  simp only [box, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The actual parametrization, with velocities u,v,w; no auxiliary rows. -/
def tang (x : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (u : ListOf r a) (v : ListOf r b) (w : ListOf r c) : Ambient a b c :=
  fun p => ∑ t, (u t p.1 * (y t p.2.1 * z t p.2.2) +
    x t p.1 * (v t p.2.1 * z t p.2.2) + x t p.1 * (y t p.2.1 * w t p.2.2))

def tangentRows (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) :
    Submodule ℂ (Ambient a b c) where
  carrier := {T | ∃ u v w, T = tang x y z u v w}
  zero_mem' := by
    refine ⟨0,0,0,?_⟩
    funext p
    simp [tang]
  add_mem' := by
    rintro _ _ ⟨u,v,w,rfl⟩ ⟨u',v',w',rfl⟩
    refine ⟨u+u',v+v',w+w',?_⟩
    funext p
    simp only [Pi.add_apply, tang, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  smul_mem' := by
    rintro d _ ⟨u,v,w,rfl⟩
    refine ⟨d • u,d • v,d • w,?_⟩
    funext p
    simp only [Pi.smul_apply, tang, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c)

theorem first_mem (i : Fin r) (u : Coords a) :
    box u (y i) (z i) ∈ tangentRows x y z := by
  refine ⟨fun t => if t = i then u else 0, 0, 0, ?_⟩
  funext p
  simp [tang,box,ite_apply,ite_mul]

theorem middle_mem (i : Fin r) (v : Coords b) :
    box (x i) v (z i) ∈ tangentRows x y z := by
  refine ⟨0, fun t => if t = i then v else 0, 0, ?_⟩
  funext p
  simp [tang,box,ite_apply,ite_mul,mul_ite]

theorem last_mem (i : Fin r) (w : Coords c) :
    box (x i) (y i) w ∈ tangentRows x y z := by
  refine ⟨0, 0, fun t => if t = i then w else 0, ?_⟩
  funext p
  simp [tang,box,ite_apply,mul_ite]

def radial (V : ListOf r a) : Submodule ℂ (Ambient a b c) :=
  limitRows (fun δ => tangentRows (x + δ • V) y z)

/-- The entire original tangent image, not just its first legs, survives. -/
theorem base_le_radial (V : ListOf r a) :
    tangentRows x y z ≤ radial x y z V := by
  rintro _ ⟨u,v,w,rfl⟩
  refine leading_mem (w := tang V y z 0 v w) fun δ _ => ?_
  refine ⟨u,v,w,?_⟩
  funext p
  simp only [tang, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Every nonzero radial parameter realizes the divided cross difference
as an actual linear combination of tangent columns. -/
theorem crossed_in_actual (V : ListOf r a) (i j : Fin r) (hx : x j = x i)
    (δ : ℂ) (hδ : δ ≠ 0) :
    box (V j - V i) (y j) (z i) ∈ tangentRows (x + δ • V) y z := by
  have h := (tangentRows (x + δ • V) y z).sub_mem
    (last_mem _ y z j (z i)) (middle_mem _ y z i (y j))
  rw [← box_sub, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hx,
    add_sub_add_left_eq_sub, ← smul_sub, box_smul] at h
  simpa only [inv_smul_smul₀ hδ] using (tangentRows (x + δ • V) y z).smul_mem δ⁻¹ h

theorem crossed_in_radial (V : ListOf r a) (i j : Fin r) (hx : x j = x i) :
    box (V j - V i) (y j) (z i) ∈ radial x y z V :=
  constant_mem (crossed_in_actual x y z V i j hx)

end

#print axioms base_le_radial
#print axioms crossed_in_actual
#print axioms crossed_in_radial

end RectangularH3.Packet
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/PacketTransfer.lean

モジュール: `PacketTransfer`。復元先: `src/PacketTransfer.lean`。SHA-256: `b12c9504192b3dfcc7cde3a409537bb8bffe4389400d1a5cd0ebddca3917a981`。

```lean
import PacketRows

/-!
# FIRST_GAP (1)-(2), without an abstract tangent model

We diagonalize nothing numerically. `pivot` is the literal crossed row at
the full destination and `drift` the simultaneous divided-difference row
at all partial destinations. Every coefficient vector whose pivot sum is
in the ordinary/base image, including a relation shared by many evaluations,
supplies its **joint** drift. Projected receiver tests still have to prove
that these rows fill the required quotient.
-/

namespace RectangularH3.Packet

noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J]

def family (f : ListOf r a) (s : Fin r → ℂ) (V : ListOf r a) (θ : ℂ) :
    ListOf r a := fun i => s i • f i + θ • V i

def pivot (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (i j : Fin r) : Ambient a b c := box (f i) (y j) (z i)

def drift (y : ListOf r b) (z : ListOf r c) (s : Fin r → ℂ)
    (V : ListOf r a) (i j : Fin r) : Ambient a b c :=
  (s j - s i)⁻¹ • box (V j - V i) (y j) (z i)

variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (s : Fin r → ℂ) (V : ListOf r a)

/-- The off-diagonal case is the literal radial cancellation divided by
the slope difference. For j=i use the ordinary first leg, with zero drift. -/
theorem normalized_radial (i j : Fin r) (hx : x j = x i) (hf : f j = f i)
    (hs : j = i ∨ s j ≠ s i) (θ : ℂ) :
    pivot y z f i j + θ • drift y z s V i j ∈ radial x y z (family f s V θ) := by
  rcases hs with rfl | hs
  · simp only [pivot,drift,sub_self,inv_zero,zero_smul,smul_zero,add_zero]
    exact base_le_radial x y z _ (first_mem x y z _ _)
  have hcross := crossed_in_radial x y z (family f s V θ) i j hx
  have heq : family f s V θ j - family f s V θ i =
      (s j - s i) • f i + θ • (V j - V i) := by
    simp only [family,hf,sub_smul,smul_sub]
    abel
  rw [heq,box_add,box_smul,box_smul] at hcross
  have h := (radial x y z (family f s V θ)).smul_mem (s j-s i)⁻¹ hcross
  rw [smul_add,inv_smul_smul₀ (sub_ne_zero.mpr hs),smul_comm _ θ] at h
  exact h

/-- Global labels e, m give evaluation and middle indices of each allowed
pair. Repeated evaluations and multiple donors use the same f, s, V, x, y, z. -/
structure Plan (J : Type*) (x f : ListOf r a) (s : Fin r → ℂ) where
  eval : J → Fin r
  mid : J → Fin r
  owner : ∀ q, x (mid q) = x (eval q)
  dest : ∀ q, f (mid q) = f (eval q)
  slope : ∀ q, mid q = eval q ∨ s (mid q) ≠ s (eval q)

def rowMap {I : Type*} (rows : J → I → ℂ) : (J → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun u := ∑ q, u q • rows q
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t u := by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum]

variable (p : Plan J x f s)

def pivotMap (p : Plan J x f s) : (J → ℂ) →ₗ[ℂ] Ambient a b c :=
  rowMap fun q => pivot y z f (p.eval q) (p.mid q)

def driftMap (p : Plan J x f s) : (J → ℂ) →ₗ[ℂ] Ambient a b c :=
  rowMap fun q => drift y z s V (p.eval q) (p.mid q)

def transfer : Submodule ℂ (Ambient a b c) :=
  limitRows (fun θ => radial x y z (family f s V θ))

theorem mixed_sum (u : J → ℂ) (θ : ℂ) :
    pivotMap x y z f s p u + θ • driftMap x y z f s V p u ∈
      radial x y z (family f s V θ) := by
  change (∑ q, u q • pivot y z f (p.eval q) (p.mid q)) +
      θ • (∑ q, u q • drift y z s V (p.eval q) (p.mid q)) ∈ _
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine (radial x y z (family f s V θ)).sum_mem fun q _ => ?_
  rw [smul_comm θ (u q), ← smul_add]
  exact (radial x y z (family f s V θ)).smul_mem _
    (normalized_radial x y z f s V _ _ (p.owner q) (p.dest q) (p.slope q) θ)

/-- Every pivot sum remains available without its partial contributions. -/
theorem pivots_le :
    LinearMap.range (pivotMap x y z f s p) ≤ transfer x y z f s V := by
  rintro _ ⟨u,rfl⟩
  exact leading_mem (w := driftMap x y z f s V p u) fun θ _ =>
    mixed_sum x y z f s V p u θ

/-- Exact ordinary-dependency overflow. The hypothesis is **one relation
in the original image**, not separate solvability in each receiver. -/
theorem overflow (u : J → ℂ)
    (hu : pivotMap x y z f s p u ∈ tangentRows x y z) :
    driftMap x y z f s V p u ∈ transfer x y z f s V :=
  cancellation_mem (v := pivotMap x y z f s p u)
    (fun θ _ => mixed_sum x y z f s V p u θ)
    (fun _ _ => base_le_radial x y z _ hu)

/-- Ordinary rows and full-pivot rows. -/
def front (p : Plan J x f s) : Submodule ℂ (Ambient a b c) :=
  tangentRows x y z ⊔ LinearMap.range (pivotMap x y z f s p)

/-- The allowed coefficient vectors are the preimage of the genuine
ordinary image, often strictly larger than the kernel of the pivot map. -/
def charges (p : Plan J x f s) : Submodule ℂ (J → ℂ) :=
  (tangentRows x y z).comap (pivotMap x y z f s p)

/-- The actual pre-projection limit test. -/
def filled (p : Plan J x f s) : Submodule ℂ (Ambient a b c) :=
  front x y z f s p ⊔
    (charges x y z f s p).map (driftMap x y z f s V p)

theorem front_le : front x y z f s p ≤ transfer x y z f s V := by
  refine sup_le ?_ (pivots_le x y z f s V p)
  intro v hv
  exact constant_mem (fun _ _ => base_le_radial x y z _ hv)

theorem filled_le : filled x y z f s V p ≤ transfer x y z f s V := by
  refine sup_le (front_le x y z f s V p) ?_
  rintro _ ⟨u,hu,rfl⟩
  exact overflow x y z f s V p u hu

/-- Lift both perturbations in the correct order, retaining the very same
labels in all spatial components. -/
theorem lift_filled (h : filled x y z f s V p = ⊤) :
    ∃ θ δ : ℂ, θ ≠ 0 ∧ δ ≠ 0 ∧
      tangentRows (x + δ • family f s V θ) y z = ⊤ := by
  have htr : transfer x y z f s V = ⊤ :=
    top_unique (h ▸ filled_le x y z f s V p)
  obtain ⟨θ,hθ,hr⟩ := exists_top htr
  obtain ⟨δ,hδ,ht⟩ := exists_top hr
  exact ⟨θ,δ,hθ,hδ,ht⟩

end

#print axioms normalized_radial
#print axioms overflow
#print axioms lift_filled

end RectangularH3.Packet
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/Coverage.lean

モジュール: `Coverage`。復元先: `src/Coverage.lean`。SHA-256: `fd0e2f5c2f8577bdd7264132f9f69882a16fef4372f99a88347c0105890b8679`。

```lean
import Lean

/-!
# Rectangular H3: the exact parameter partition of the manuscript

This module is deliberately independent of Mathlib and tensor algebra.
The deficit is an explicit parameter; the partition holds for every natural deficit.
No geometric statement or certificate is imported as an axiom.
-/
namespace RectangularH3

def L (a b : Nat) : Nat := a + b - 2

def Upper (a b : Nat) : Nat := (a - 1) * (b - 1)

structure Strict (a b c : Nat) : Prop where
  first : 4 ≤ a
  ordered₁ : a ≤ b
  ordered₂ : b < c
  upper : c < Upper a b

structure Inclusive (a b c : Nat) : Prop where
  first : 4 ≤ a
  ordered₁ : a ≤ b
  ordered₂ : b < c
  upper : c ≤ Upper a b

theorem inclusive_cases {a b c : Nat} (h : Inclusive a b c) :
    Strict a b c ∨ c = Upper a b := by
  rcases Nat.lt_or_eq_of_le h.upper with hlt | heq
  · exact Or.inl ⟨h.first, h.ordered₁, h.ordered₂, hlt⟩
  · exact Or.inr heq

/-- Section 4 uses arguments with addition in place of Nat subtraction.
For example, lower means c+6 ≤ 2L and upper means 2L ≤ c+5. -/
inductive Piece (a b c E : Nat) : Prop where
  | firstAxes (ha : a ≤ 12) : Piece a b c E
  | largeFirst (ha : 48 ≤ a) : Piece a b c E
  | smallWide (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : 65 ≤ b) : Piece a b c E
  | early (hc : c ≤ L a b + 4) : Piece a b c E
  | smallDeficit (hE : E ≤ 3 * b) : Piece a b c E
  | smallLower (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : b ≤ 64)
      (hc : L a b + 5 ≤ c) (hc' : c + 6 ≤ 2 * L a b) :
      Piece a b c E
  | smallUpper34 (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : b ≤ 34)
      (hc : 2 * L a b ≤ c + 5) (hE : 3 * b < E) : Piece a b c E
  | smallUpper35 (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : 35 ≤ b) (hb' : b ≤ 64)
      (hc : 2 * L a b ≤ c + 5) (hE : 3 * b < E) : Piece a b c E
  | outer (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : 400 * a ≤ b) : Piece a b c E
  | braid (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : 4 * a ≤ b) (hb' : b < 400 * a)
      (hc : L a b + 5 ≤ c) (hc' : c ≤ L a b + b) : Piece a b c E
  | projective (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : 4 * a ≤ b)
      (hc : L a b + b < c) : Piece a b c E
  | centered (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : b < 4 * a)
      (hc : L a b + 5 ≤ c) (hc' : c + 6 ≤ 2 * L a b) : Piece a b c E
  | upper47 (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : b < 4 * a)
      (hc : 2 * L a b ≤ c + 5) : Piece a b c E

/-- The covering partition has no omitted integer seam. -/
theorem partition (a b c E : Nat) : Piece a b c E := by
  by_cases h₁ : a ≤ 12
  · exact .firstAxes h₁
  by_cases h₂ : 48 ≤ a
  · exact .largeFirst h₂
  by_cases hr : c ≤ L a b + 4
  · exact .early hr
  by_cases he : E ≤ 3 * b
  · exact .smallDeficit he
  have hlate : L a b + 5 ≤ c := by omega
  by_cases hs : a ≤ 24
  · have ha : 13 ≤ a := by omega
    by_cases hw : 65 ≤ b
    · exact .smallWide ha hs hw
    have hb : b ≤ 64 := by omega
    by_cases hlow : c + 6 ≤ 2 * L a b
    · exact .smallLower ha hs hb hlate hlow
    have hup : 2 * L a b ≤ c + 5 := by omega
    by_cases hb34 : b ≤ 34
    · exact .smallUpper34 ha hs hb34 hup (by omega)
    · exact .smallUpper35 ha hs (by omega) hb hup (by omega)
  · have ha : 25 ≤ a := by omega
    have ha' : a ≤ 47 := by omega
    by_cases ho : 400 * a ≤ b
    · exact .outer ha ha' ho
    by_cases hw : 4 * a ≤ b
    · by_cases ht : c ≤ L a b + b
      · exact .braid ha ha' hw (by omega) hlate ht
      · exact .projective ha ha' hw (by omega)
    · by_cases hlow : c + 6 ≤ 2 * L a b
      · exact .centered ha ha' (by omega) hlate hlow
      · exact .upper47 ha ha' (by omega) (by omega)

theorem early_split {l c : Nat} (h : c ≤ l + 4) :
    c < l ∨ c = l ∨ c = l + 1 ∨ c = l + 2 ∨ c = l + 3 ∨ c = l + 4 := by
  omega

#print axioms inclusive_cases
#print axioms partition
#print axioms early_split

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/GridBase.lean

モジュール: `GridBase`。復元先: `src/GridBase.lean`。SHA-256: `86d487adbeac2a0cae1d20580799f2e4d17532cff6d2e92acfa1a1ebc0b46c01`。

```lean
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Reused from the merged upstream reduction R1, blob 34ef7941b6dc9418c877acd25fef135c4b446715.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.lean
Apache-2.0; original contributors retain credit. Only namespace renamed for
standalone research CI; this is not a new mathematical result. -/

namespace ResearchVerification.Friedland.BoundedGrid.Grid

open MvPolynomial

/-- A nonzero polynomial of total degree at most `D` has a nonzero value on
`{0, …, D}` in each coordinate, even if the ambient variable type is infinite. -/
lemma nonvanishing {V : Type*} (P : MvPolynomial V ℂ) (D : ℕ)
    (hP : P ≠ 0) (hd : P.totalDegree ≤ D) :
    ∃ v : V → Fin (D+1), eval (fun i => ((v i).val : ℂ)) P ≠ 0 := by
  classical
  by_contra! hall
  obtain ⟨n,f,hf,Q,rfl⟩ := exists_fin_rename P
  apply hP
  suffices hQ : Q=0 by rw [hQ,map_zero]
  let castGrid : Fin (D+1) ↪ ℂ := ⟨fun j => (j.val : ℂ),fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  let S : Finset ℂ := Finset.univ.map castGrid
  apply eq_zero_of_eval_zero_at_prod_finset Q (fun _ => S)
  · intro i
    have hq := (degreeOf_le_totalDegree (rename f Q) (f i)).trans hd
    rw [degreeOf_rename_of_injective hf] at hq
    simpa [S] using Nat.lt_succ_of_le hq
  · intro x hx
    have hhit (i : Fin n) : ∃ j : Fin (D+1), castGrid j=x i := by
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp (hx i)
      exact ⟨j,hj⟩
    choose u hu using hhit
    let v := Function.extend f u (fun _ => (0 : Fin (D+1)))
    have he : (fun i => ((v i).val : ℂ)) ∘ f=x := by
      funext i
      change ((Function.extend f u (fun _ => (0 : Fin (D+1))) (f i)).val : ℂ) = x i
      rw [hf.extend_apply]
      exact hu i
    simpa only [eval_rename,he] using hall v

/-- A degree bound on each entry bounds the determinant through the Leibniz formula. -/
lemma degree_det {I V : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I (MvPolynomial V ℂ))
    (d : ℕ) (hd : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ d*Fintype.card I := by
  classical
  have ci (z : ℤ) : ((z : MvPolynomial V ℂ)).totalDegree=0 := by
    rw [← map_intCast (C : ℂ →+* MvPolynomial V ℂ) z,totalDegree_C]
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [ci,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_sum (fun i _ => hd (σ i) i)).trans_eq (by simp [Nat.mul_comm])

/-- A surjective specialization of an entrywise quadratic matrix can be chosen with
all parameter coordinates integers between zero and twice the number of rows. -/
lemma quadratic_matrix {I J V : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (hm : ∀ i j, (M i j).totalDegree ≤ 2)
    (x₀ : V → ℂ) (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ v : V → Fin (2*Fintype.card I+1),
      Function.Surjective (M.map (eval (fun i => ((v i).val : ℂ)))).mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let L := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have hs (x : V → ℂ) : eval x L.det = (M.map (eval x)*B).det := by
    have hb : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show L = _ from rfl,Matrix.map_mul,hb]
  have h₁ : eval x₀ L.det=1 := by rw [hs,hB,Matrix.det_one]
  have hn : L.det≠0 := by intro h; rw [h,map_zero] at h₁; exact zero_ne_one h₁
  have hd : L.det.totalDegree ≤ 2*Fintype.card I := by
    apply degree_det
    intro i j
    change (∑ k, M i k * C (B k j)).totalDegree ≤ 2
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,add_zero] using hm i k)
  obtain ⟨v,hv⟩ := nonvanishing L.det _ hn hd
  refine ⟨v,?_⟩
  let x : V → ℂ := fun i => ((v i).val : ℂ)
  have hdet : (M.map (eval x)*B).det≠0 := hs x ▸ hv
  have hsur : Function.Surjective (M.map (eval x)*B).mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro y
  obtain ⟨u,hu⟩ := hsur y
  exact ⟨B.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩

end ResearchVerification.Friedland.BoundedGrid.Grid

namespace ResearchVerification.Friedland.BoundedGrid

/-- One complex spanning tangent configuration gives a configuration whose
factor coordinates are integers between zero and twice the tensor dimension. -/
theorem bounded_of_witness {a b c r : ℕ} (h :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k) +
          x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    ∃ x : Fin r → Fin a → Fin (2*(a*b*c)+1), ∃ y : Fin r → Fin b → Fin (2*(a*b*c)+1),
      ∃ z : Fin r → Fin c → Fin (2*(a*b*c)+1), ∀ T : Fin a → Fin b → Fin c → ℂ,
        ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  classical
  let I := Fin a × Fin b × Fin c
  let J := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let M : Matrix I J (MvPolynomial J ℂ) := fun (i,j,k) (t,s) =>
    match s with
    | .inl v => if v=i then MvPolynomial.X (t,.inr (.inl j)) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inl v) => if v=j then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inr v) => if v=k then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inl j)) else 0
  have degree (s t : J) : ((MvPolynomial.X s : MvPolynomial J ℂ)*MvPolynomial.X t).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hm : ∀ i j, (M i j).totalDegree ≤ 2 := by
    rintro ⟨i,j,k⟩ ⟨t,v|v|v⟩ <;> simp only [M] <;> split <;> first | apply degree | simp
  have action (p q : J → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) :
      (M.map (MvPolynomial.eval p)).mulVec q (i,j,k) = ∑ t : Fin r,
        (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr k)))) := by
    change (∑ s : J, MvPolynomial.eval p (M (i,j,k) s)*q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [M,apply_ite,ite_mul,Finset.sum_ite_eq']
    ring
  let pack (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) : J → ℂ :=
    fun (t,s) => s.elim (x t) (Sum.elim (y t) (z t))
  obtain ⟨x,y,z,hspan⟩ := h
  have hs : Function.Surjective (M.map (MvPolynomial.eval (pack x y z))).mulVec := by
    intro T
    obtain ⟨u,v,w,hu⟩ := hspan fun i j k => T (i,j,k)
    refine ⟨pack u v w,?_⟩
    funext ⟨i,j,k⟩
    rw [action]
    exact (hu i j k).symm
  have hcard : Fintype.card I = a*b*c := by simp [I,Nat.mul_assoc]
  obtain ⟨g₀,hg₀⟩ := Grid.quadratic_matrix M hm (pack x y z) hs
  let g (s : J) : Fin (2*(a*b*c)+1) := Fin.cast (congrArg (fun n => 2*n+1) hcard) (g₀ s)
  have hg : Function.Surjective (M.map (MvPolynomial.eval (fun s => ((g s).val : ℂ)))).mulVec := hg₀
  refine ⟨fun t i => g (t,.inl i), fun t j => g (t,.inr (.inl j)), fun t k => g (t,.inr (.inr k)), ?_⟩
  intro T
  obtain ⟨q,hq⟩ := hg (fun s => T s.1 s.2.1 s.2.2)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)), fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (action _ q i j k)

end ResearchVerification.Friedland.BoundedGrid

#print axioms ResearchVerification.Friedland.BoundedGrid.bounded_of_witness
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/Target.lean

モジュール: `Target`。復元先: `src/Target.lean`。SHA-256: `82fcfd1e068796a23e5d5f460ecfe04a19a7f36819283bdfc5db641c88d81c4b`。

```lean
import Coverage
import GridBase
import Mathlib.Algebra.Order.Floor.Div

/-!
# Rectangular H3: day-one assembly against the exact bounded-grid target

The inputs below are explicit propositions, not axioms or admitted lemmas.
This file proves that their genuine complex tangent witnesses imply the literal
official grid statement. Formalizing the individual geometric inputs remains
separate. See the manuscript's Proposition 2 and Section 4.
-/

namespace RectangularH3

open scoped Nat BigOperators

def expected (a b c : Nat) : Nat :=
  a * b * c ⌈/⌉ (a + b + c - 2)

def deficit (a b c : Nat) : Nat := a * b - expected a b c

def ComplexSpan (a b c r : Nat) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))

def GridSpan (a b c r : Nat) : Prop :=
  let D := 2 * (a * b * c) + 1
  ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
          ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
          ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

/-- The literal official H3 target, not a generic-rank paraphrase. -/
def H3Exact : Prop :=
  ∀ a b c : Nat, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D,
    ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

/-- Reused arbitrary-three-axis grid interpolation; both the bound and
the quantifier order are exactly those of the official target. -/
theorem grid_of_complex {a b c r : Nat} (h : ComplexSpan a b c r) :
    GridSpan a b c r :=
  ResearchVerification.Friedland.BoundedGrid.bounded_of_witness h

theorem exact_iff_grid :
    H3Exact ↔ ∀ a b c : Nat, Strict a b c → GridSpan a b c (expected a b c) := by
  constructor
  · intro h a b c h₀
    exact h a b c h₀.first h₀.ordered₁ h₀.ordered₂ h₀.upper
  · intro h a b c ha hab hbc hc
    exact h a b c ⟨ha, hab, hbc, hc⟩

abbrev SpanAt (a b c : Nat) : Prop := ComplexSpan a b c (expected a b c)

/-- Exactly the sufficient-region statements required by the manuscript's
coverage theorem. This structure has no inhabitant asserted here. -/
structure PaperInputs : Prop where
  firstAxes : ∀ {a b c}, Strict a b c → a ≤ 12 → SpanAt a b c
  largeFirst : ∀ {a b c}, Strict a b c → 48 ≤ a → SpanAt a b c
  smallWide : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 65 ≤ b → SpanAt a b c
  early : ∀ {a b c}, Strict a b c → c ≤ L a b + 4 → SpanAt a b c
  smallDeficit : ∀ {a b c}, Strict a b c → deficit a b c ≤ 3 * b → SpanAt a b c
  smallLower : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 64 →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  smallUpper34 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  smallUpper35 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  outer : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 400 * a ≤ b → SpanAt a b c
  braid : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b → b < 400 * a →
    L a b + 5 ≤ c → c ≤ L a b + b → SpanAt a b c
  projective : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b →
    L a b + b < c → SpanAt a b c
  centered : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  upper47 : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    2 * L a b ≤ c + 5 → SpanAt a b c

theorem span_of_paper_inputs (p : PaperInputs) {a b c : Nat} (h : Strict a b c) :
    SpanAt a b c := by
  cases partition a b c (deficit a b c) with
  | firstAxes ha => exact p.firstAxes h ha
  | largeFirst ha => exact p.largeFirst h ha
  | smallWide ha ha' hb => exact p.smallWide h ha ha' hb
  | early hc => exact p.early h hc
  | smallDeficit hE => exact p.smallDeficit h hE
  | smallLower ha ha' hb hc hc' => exact p.smallLower h ha ha' hb hc hc'
  | smallUpper34 ha ha' hb hc he => exact p.smallUpper34 h ha ha' hb hc he
  | smallUpper35 ha ha' hb hb' hc he => exact p.smallUpper35 h ha ha' hb hb' hc he
  | outer ha ha' hb => exact p.outer h ha ha' hb
  | braid ha ha' hb hb' hc hc' => exact p.braid h ha ha' hb hb' hc hc'
  | projective ha ha' hb hc => exact p.projective h ha ha' hb hc
  | centered ha ha' hb hc hc' => exact p.centered h ha ha' hb hc hc'
  | upper47 ha ha' hb hc => exact p.upper47 h ha ha' hb hc

theorem official_of_paper_inputs (p : PaperInputs) : H3Exact :=
  exact_iff_grid.mpr (fun _ _ _ h => grid_of_complex (span_of_paper_inputs p h))

#print axioms grid_of_complex
#print axioms exact_iff_grid
#print axioms span_of_paper_inputs
#print axioms official_of_paper_inputs

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/PacketTarget.lean

モジュール: `PacketTarget`。復元先: `src/PacketTarget.lean`。SHA-256: `0220a828d0feded92d61fe14342a71e51f7bb64420f31d4fa84adb36c0b435f0`。

```lean
import PacketTransfer
import Target

/-! From a genuine packet test to the exact H3 complex and bounded-grid interfaces. -/
namespace RectangularH3.Packet

noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J]
variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (s : Fin r → ℂ) (V : ListOf r a) (p : Plan J x f s)

theorem complex_of_top (h : tangentRows x y z = ⊤) : ComplexSpan a b c r := by
  refine ⟨x,y,z,?_⟩
  intro T
  have hh : (fun ijk => T ijk.1 ijk.2.1 ijk.2.2) ∈ tangentRows x y z := by
    rw [h]
    exact Submodule.mem_top
  obtain ⟨u,v,w,he⟩ := hh
  exact ⟨u,v,w,fun i j k => congrFun he (i,j,k)⟩

theorem complex_of_filled (h : filled x y z f s V p = ⊤) :
    ComplexSpan a b c r := by
  obtain ⟨θ,δ,_,_,ht⟩ := lift_filled x y z f s V p h
  exact complex_of_top _ y z ht

theorem grid_of_filled (h : filled x y z f s V p = ⊤) :
    GridSpan a b c r :=
  grid_of_complex (complex_of_filled x y z f s V p h)

/-- A projected test is sufficient when the actual front covers the
projection kernel, and all residual classes can be hit jointly by allowed
ordinary-dependency charges. No direct ambient determinant is evaluated. -/
theorem filled_of_residual {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (π : Ambient a b c →ₗ[ℂ] Q)
    (hfront : LinearMap.ker π ≤ front x y z f s p)
    (hres : ∀ q : Q, ∃ u ∈ charges x y z f s p, π (driftMap x y z f s V p u) = q) :
    filled x y z f s V p = ⊤ := by
  apply top_unique
  intro t _
  obtain ⟨u,hu,he⟩ := hres (π t)
  have hk : t - driftMap x y z f s V p u ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker,map_sub,he,sub_self]
  have hv : driftMap x y z f s V p u ∈
      (charges x y z f s p).map (driftMap x y z f s V p) :=
    Submodule.mem_map.mpr ⟨u,hu,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,hfront hk,_,hv, sub_add_cancel _ _⟩

theorem grid_of_residual {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (π : Ambient a b c →ₗ[ℂ] Q)
    (hfront : LinearMap.ker π ≤ front x y z f s p)
    (hres : ∀ q : Q, ∃ u ∈ charges x y z f s p, π (driftMap x y z f s V p u) = q) :
    GridSpan a b c r :=
  grid_of_filled x y z f s V p (filled_of_residual x y z f s V p π hfront hres)

end

#print axioms complex_of_filled
#print axioms grid_of_filled
#print axioms grid_of_residual

end RectangularH3.Packet
```


### Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave104/Canonical/MatchingSliceGeometry104.lean

モジュール: `MatchingSliceGeometry104`。復元先: `src/MatchingSliceGeometry104.lean`。SHA-256: `f1659a407737fa81552449a1ed2f204f7d3fb85ce5b474acbefbe2556e41b551`。

```lean
import MatchingSliceLocal104
import PacketTarget
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Nat.ModEq

namespace RectangularH3.Boundary
open scoped BigOperators
open Packet Matrix MvPolynomial

noncomputable section

private def axis104 {c : ℕ} (k : Fin c) : Coords c :=
  fun j => if j=k then 1 else 0

private def liftMatchSlice104 {a b c : ℕ} (k : Fin c) (v : Fin a × Fin b → ℂ) :
    Ambient c a b :=
  fun p => axis104 k p.1 * v (p.2.1,p.2.2)

private theorem liftMatch_box104 {a b c : ℕ} (k : Fin c) (y : Coords a) (z : Coords b) :
    liftMatchSlice104 k (fun p => y p.1*z p.2)=box (axis104 k) y z := rfl

/-- Cyclic matching along the first factor, exact case 2 of the paper's
matching degeneration. The surviving crossed rows are literal divided
differences of two genuine tangent arms in a single common family. -/
theorem rectangular_matching_slices104 {a b c r t : ℕ}
    (hc : 2≤c) (ha : 2*t≤a) (hb : 2*t≤b) (hslots : c*t≤r)
    (hN : (a-t)*(b-t)-t*t≤r-2*t) :
    GridSpan c a b r := by
  classical
  let _ : NeZero c := ⟨by omega⟩
  let π := finRotate c
  have hnf (k : Fin c) : π.symm k ≠ k := by
    intro h
    have hh := congrArg π h
    rw [π.apply_symm_apply] at hh
    have hh' : π k=k+1 := finRotate_apply k
    rw [hh'] at hh
    have hi := congrArg Fin.val hh
    rw [Fin.add_def] at hi
    change k.val=(k.val+1%c)%c at hi
    rw [Nat.mod_eq_of_lt (by omega : 1<c)] at hi
    have hm : k.val+0 ≡ k.val+1 [MOD c] := by
      change (k.val+0)%c=(k.val+1)%c
      simpa only [Nat.add_zero,Nat.mod_eq_of_lt k.isLt] using hi
    have hz := Nat.ModEq.add_left_cancel' k.val hm
    change (0:Nat)%c=1%c at hz
    rw [Nat.zero_mod,Nat.mod_eq_of_lt (by omega : 1<c)] at hz
    exact (by decide : (0:Nat)≠1) hz
  obtain ⟨slot⟩ : Nonempty ((Fin c × Fin t) ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_prod,Fintype.card_fin] using hslots)
  let own (k : Fin c) : Fin t ↪ Fin r :=
    ⟨fun p => slot (k,p),fun _ _ h => congrArg Prod.snd (slot.injective h)⟩
  let donor (k : Fin c) := own (π.symm k)
  have hdisj (k : Fin c) (p q : Fin t) : own k p ≠ donor k q := by
    intro h
    exact hnf k (congrArg Prod.fst (slot.injective h)).symm
  obtain ⟨data,hdata⟩ := shared_matching_slices104 own donor hdisj ha hb hN
  let x : ListOf r c := Function.extend slot (fun u => axis104 u.1) 0
  let V : ListOf r c :=
    Function.extend slot (fun u => (u.2.val : ℂ) • axis104 (π u.1)) 0
  let y : ListOf r a := fun p i => data (p,.inl i)
  let z : ListOf r b := fun p j => data (p,.inr j)
  let S := radial x y z V
  have hx (k : Fin c) (p : Fin t) : x (own k p)=axis104 k :=
    slot.injective.extend_apply _ _ (k,p)
  have hv (k : Fin c) (p : Fin t) :
      V (own k p)=(p.val : ℂ) • axis104 (π k) :=
    slot.injective.extend_apply _ _ (k,p)
  have hcross (k : Fin c) (p q : Fin t) :
      box (axis104 k) (y (donor k p)) (z (donor k q)) ∈ S := by
    by_cases h : p=q
    · subst q
      exact base_le_radial x y z V (first_mem x y z (donor k p) (axis104 k))
    · have hdiff : (p.val : ℂ)-(q.val : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (fun hh => h (Fin.ext (Nat.cast_injective hh)))
      have hrow := crossed_in_radial x y z V (donor k q) (donor k p)
        ((hx (π.symm k) p).trans (hx (π.symm k) q).symm)
      change box (V (own (π.symm k) p)-V (own (π.symm k) q))
        (y (donor k p)) (z (donor k q)) ∈ S at hrow
      rw [hv,hv,π.apply_symm_apply,←sub_smul,box_smul] at hrow
      simpa only [inv_smul_smul₀ hdiff] using S.smul_mem ((p.val:ℂ)-(q.val:ℂ))⁻¹ hrow
  let A (k : Fin c) := (matchSliceMatrix104 (own k) (donor k)).map (eval data)
  have hcol (k : Fin c) (u : MatchSliceCol104 a b r t) :
      liftMatchSlice104 k (fun p => A k p u) ∈ S := by
    rcases u with (⟨d,u|u⟩|p) | ⟨p,q⟩
    · have hm := base_le_radial x y z V (middle_mem x y z (own k d) (axis104 u))
      rw [hx] at hm
      convert hm using 1
      funext p
      simp only [A,matchSliceMatrix104,sliceMatrix,Matrix.map_apply,liftMatchSlice104,
        apply_ite,eval_X,map_zero,box,axis104,z]
      split <;> simp [*]
    · have hm := base_le_radial x y z V (last_mem x y z (own k d) (axis104 u))
      rw [hx] at hm
      convert hm using 1
      funext p
      simp only [A,matchSliceMatrix104,sliceMatrix,Matrix.map_apply,liftMatchSlice104,
        apply_ite,eval_X,map_zero,box,axis104,y]
      split <;> simp [*]
    · simpa only [A,matchSliceMatrix104,sliceMatrix,Matrix.map_apply,map_mul,eval_X,
        ←liftMatch_box104,y,z] using
        base_le_radial x y z V (first_mem x y z p (axis104 k))
    · simpa only [A,matchSliceMatrix104,Matrix.map_apply,map_mul,eval_X,
        ←liftMatch_box104,y,z] using hcross k p q
  have hs (k : Fin c) (v : Fin a × Fin b → ℂ) : liftMatchSlice104 k v ∈ S := by
    obtain ⟨w,rfl⟩ := hdata k v
    have he : liftMatchSlice104 k ((A k).mulVec w) =
        ∑ j, w j • liftMatchSlice104 k (fun p => A k p j) := by
      funext p
      simp only [liftMatchSlice104,Matrix.mulVec_apply_eq_sum,Finset.mul_sum,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]
    exact S.sum_mem fun j _ => S.smul_mem _ (hcol _ _)
  have hS : S=⊤ := by
    apply top_unique
    intro T _
    have he : T=∑ k : Fin c, liftMatchSlice104 k (fun p => T (k,p.1,p.2)) := by
      funext p
      simp [liftMatchSlice104,axis104,Finset.sum_apply,ite_mul]
    rw [he]
    exact S.sum_mem fun k _ => hs k _
  obtain ⟨δ,_,hδ⟩ := exists_top hS
  exact grid_of_complex (complex_of_top _ y z hδ)

end

#print axioms rectangular_matching_slices104
end RectangularH3.Boundary
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/Plateau.lean

モジュール: `Plateau`。復元先: `src/Plateau.lean`。SHA-256: `e05e9ca1bd4d780c286a7e61aea5d75765508caab0acc23989efc86c46e84ad6`。

```lean
import Target

/-! Manuscript Lemma 4: the unchanged-rank projection step, and the
ceiling calculation at the inclusive endpoint. The boundary geometry is
not assumed or asserted here. -/

namespace RectangularH3

open scoped Nat BigOperators

theorem ceil_eq_iff {n d r : Nat} (hd : 0 < d) (hr : 0 < r) :
    n ⌈/⌉ d = r ↔ d * (r - 1) < n ∧ n ≤ d * r := by
  constructor
  · intro h
    constructor
    · by_contra! hle
      have : n ⌈/⌉ d ≤ r - 1 := (_root_.ceilDiv_le_iff_le_mul hd).2 hle
      omega
    · exact (_root_.ceilDiv_le_iff_le_mul hd).1 (le_of_eq h)
  · rintro ⟨hlo, hhi⟩
    have hu : n ⌈/⌉ d ≤ r := (_root_.ceilDiv_le_iff_le_mul hd).2 hhi
    by_contra hne
    have hh : n ⌈/⌉ d ≤ r - 1 := by omega
    have : n ≤ d * (r - 1) := (_root_.ceilDiv_le_iff_le_mul hd).1 hh
    omega

/-- Natural-number version of the interval inequalities, with denominators
cleared. In the manuscript E>0 then gives the closed interval by division. -/
theorem critical_plateau {a b c r : Nat} (h₁ : 2 ≤ a + b) (hr : 0 < r)
    (hmax : r ≤ a*b) (hd : 0 < L a b + c) :
    expected a b c = r ↔
      (r-1) * L a b < (a*b-r+1) * c ∧ (a*b-r) * c ≤ r * L a b := by
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hsplit₁ : a*b*c = (r-1)*c+(a*b-r+1)*c := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hsplit₂ : a*b*c = r*c+(a*b-r)*c := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hp₁ : (L a b+c)*(r-1) = (r-1)*L a b+(r-1)*c := by
    rw [Nat.mul_comm (L a b+c), Nat.mul_add]
  have hp₂ : (L a b+c)*r = r*L a b+r*c := by
    rw [Nat.mul_comm (L a b+c), Nat.mul_add]
  unfold expected
  rw [hden, ceil_eq_iff hd hr, hp₁, hp₂]
  constructor
  · rintro ⟨hlo,hhi⟩
    constructor
    · rw [hsplit₁] at hlo
      omega
    · rw [hsplit₂] at hhi
      omega
  · rintro ⟨hlo,hhi⟩
    constructor
    · rw [hsplit₁]
      omega
    · rw [hsplit₂]
      omega

/-- Coordinate projection suffices for the preserved-number-of-labels
argument; a general linear projection is not needed for this interface. -/
theorem span_project_last {a b c c' r : Nat} (hc : c' ≤ c)
    (h : ComplexSpan a b c r) : ComplexSpan a b c' r := by
  classical
  obtain ⟨x,y,z,hspan⟩ := h
  let emb : Fin c' → Fin c := Fin.castLE hc
  refine ⟨x, y, fun t k => z t (emb k), ?_⟩
  intro T
  let extended : Fin a → Fin b → Fin c → ℂ :=
    fun i j k => if hk : k.val < c' then T i j ⟨k.val,hk⟩ else 0
  obtain ⟨u,v,w,hw⟩ := hspan extended
  refine ⟨u,v,fun t k => w t (emb k), ?_⟩
  intro i j k
  simpa [extended,emb,k.isLt] using hw i j (emb k)

theorem grid_on_smaller_critical_plateau {a b c c' : Nat} (hc : c' ≤ c)
    (he : expected a b c' = expected a b c) (h : SpanAt a b c) :
    GridSpan a b c' (expected a b c') := by
  rw [he]
  exact grid_of_complex (span_project_last hc h)

/-- Arithmetic only: at the inclusive boundary the critical number of
labels is c+1. This is independent of the existence of a tangent witness. -/
theorem inclusive_expected {a b c : Nat} (ha : 4 ≤ a) (hb : a ≤ b)
    (hc : c = Upper a b) : expected a b c = c + 1 := by
  have hsplit : a*b = (a-1)*(b-1) + (a-1) + (b-1) + 1 := by
    calc
      a*b = ((a-1)+1)*((b-1)+1) := congrArg₂ (· * ·) (by omega) (by omega)
      _ = _ := by ring
  have hprod : a*b = L a b + c + 1 := by unfold L Upper at *; omega
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hd : 0 < L a b+c := by unfold L; omega
  have hcd : c ≤ L a b + c := Nat.le_add_left c (L a b)
  have hcpos : 0 < c := by
    rw [hc]
    unfold Upper
    exact Nat.mul_pos (by omega) (by omega)
  have hn : a*b*c = (L a b+c)*c+c := by rw [hprod, Nat.add_mul, Nat.one_mul]
  unfold expected
  rw [hden, ceil_eq_iff hd (by omega), Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, hn]
  constructor
  · omega
  · omega

#print axioms ceil_eq_iff
#print axioms critical_plateau
#print axioms span_project_last
#print axioms grid_on_smaller_critical_plateau
#print axioms inclusive_expected

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave107/Reverse/OfficialCore107.lean

モジュール: `OfficialCore107`。復元先: `src/OfficialCore107.lean`。SHA-256: `6ab678e9ce5c8601e0bb7bbc9df381de91152c41e9cf64f8d9f56471c4f58f48`。

```lean
import Plateau

/-! The ceiling is evaluated at the literal format.  One may project only
from a larger c having *the same* rank.  The witness is first regarded as
complex; after projection the existing interpolation theorem reselects the
smaller bounded grid, rather than silently reusing an oversized grid.
Domain P can be the whole strict interior, or the live upstream child. -/
namespace RectangularH3.Backwards107
open scoped Nat BigOperators

abbrev Scope := Nat → Nat → Nat → Prop
abbrev Goal (a b c : Nat) := GridSpan a b c (expected a b c)
def All (P : Scope) : Prop :=
  ∀ a b c, Strict a b c → P a b c → Goal a b c

/-- End of a consecutive critical-rank plateau within P. The P check is
essential if a carved-out format interrupts a plateau. -/
def Cap (P : Scope) (a b c : Nat) : Prop :=
  c + 1 < Upper a b → P a b (c+1) → expected a b (c+1) ≠ expected a b c

def Ends (P : Scope) : Prop :=
  ∀ a b c, Strict a b c → P a b c → Cap P a b c → Goal a b c

private theorem reach {P : Scope} {a b : Nat} (n : Nat) :
    ∀ c, Strict a b c → P a b c → Upper a b ≤ c+n →
    ∃ d, c ≤ d ∧ Strict a b d ∧ P a b d ∧ Cap P a b d ∧
      expected a b d = expected a b c := by
  induction n with
  | zero =>
    intro c hs _ hn
    have := hs.upper
    omega
  | succ n ih =>
    intro c hs hp hn
    by_cases hc : Cap P a b c
    · exact ⟨c,le_rfl,hs,hp,hc,rfl⟩
    unfold Cap at hc
    push Not at hc
    obtain ⟨h1,hp1,he⟩ := hc
    have hb := hs.ordered₂
    obtain ⟨d,hcd,hd,pd,cd,ed⟩ :=
      ih (c+1) ⟨hs.first,hs.ordered₁,by omega,h1⟩ hp1 (by omega)
    exact ⟨d,by omega,hd,pd,cd,ed.trans he⟩

theorem all_iff_ends {P : Scope} : All P ↔ Ends P := by
  constructor
  · intro h a b c hs hp _
    exact h a b c hs hp
  intro h a b c hs hp
  obtain ⟨d,hcd,hd,pd,cd,ed⟩ := reach (Upper a b) c hs hp (by omega)
  apply grid_on_smaller_critical_plateau hcd ed.symm
  obtain ⟨x,y,z,hspan⟩ := h a b d hd pd cd
  exact ⟨fun t i => ((x t i).val : ℂ), fun t j => ((y t j).val : ℂ),
    fun t k => ((z t k).val : ℂ), hspan⟩

def full : Scope := fun _ _ _ => True

theorem official_iff_ends : H3Exact ↔ Ends full := by
  rw [exact_iff_grid, ← all_iff_ends]
  exact ⟨fun h a b c hs _ => h a b c hs, fun h a b c hs => h a b c hs trivial⟩

/-- Literal four exclusions of H3.R1.H2; the H2 here is a child of H3. -/
def child : Scope := fun a b c =>
  (a,c) ≠ (4,b+1) ∧ (a,c) ≠ (5,b+1) ∧
  (∀ k : Nat, (a,b,c) ≠ (4,2*k,2*k+2)) ∧
  (∀ k : Nat, (a,b,c) ≠ (6,2*k,2*k+4))

#print axioms all_iff_ends
#print axioms official_iff_ends
end RectangularH3.Backwards107
```


### Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LeanRound127/Early/EarlyDiagonal127.lean

モジュール: `EarlyDiagonal127`。復元先: `src/EarlyDiagonal127.lean`。SHA-256: `112c0228cd2d56b6ada3e9c91431c4d3e9fb8925bfedcf8aa772098c90b473fc`。

```lean
import MatchingSliceGeometry104
import OfficialCore107

namespace RectangularH3.Backwards107
open scoped Nat BigOperators

private theorem swap_grid127 {a b c r : Nat} (h : GridSpan a b c r) :
    GridSpan b a c r := by
  have he : a*b*c=b*a*c := by rw [Nat.mul_comm a b]
  dsimp only [GridSpan] at h ⊢
  rw [he] at h
  obtain ⟨x,y,z,hs⟩ := h
  refine ⟨y,x,z,?_⟩
  intro T
  obtain ⟨u,v,w,hw⟩ := hs (fun j i k => T i j k)
  refine ⟨v,u,w,?_⟩
  intro i j k
  rw [hw j i k]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Even first-axis diagonal: the archived matching construction, not a
new slot or abstract rank hypothesis. -/
theorem even_diagonal_left127 {k b : Nat} (hk : 2 ≤ k) (hb : 4 ≤ b) :
    Goal (2*k) b (L (2*k) b) := by
  let d := L (2*k) b
  have hden : 2*k+b+d-2 = 2*d := by dsimp [d,L]; omega
  have hd : 0 < 2*d := by dsimp [d,L]; omega
  have hn : 2*k*b*d = (2*d)*(b*k) := by ring
  have he : expected (2*k) b d = b*k := by
    unfold expected
    rw [hden,hn]
    apply Nat.le_antisymm
    · exact (ceilDiv_le_iff_le_mul hd).2 le_rfl
    · apply Nat.le_of_mul_le_mul_left _ hd
      exact (ceilDiv_le_iff_le_mul hd).1 le_rfl
  have hsub : d-k+2=b+k := by dsimp [d,L]; omega
  have hmul : k*(d-k)+2*k=b*k+k*k := by
    calc
      _ = k*(d-k+2) := by ring
      _ = _ := by rw [hsub]; ring
  have hN : (2*k-k)*(d-k)-k*k ≤ b*k-2*k := by
    rw [show 2*k-k=k by omega]
    omega
  change GridSpan (2*k) b d (expected (2*k) b d)
  rw [he]
  exact swap_grid127 (Boundary.rectangular_matching_slices104
    (a:=2*k) (b:=d) (c:=b) (r:=b*k) (t:=k)
    (by omega) le_rfl (by dsimp [d,L]; omega) le_rfl hN)

theorem even_diagonal_grid127 {a b : Nat} (ha : 4≤a) (hb : 4≤b)
    (h : Even a ∨ Even b) :
    Goal a b (L a b) := by
  rcases h with ⟨s,hs⟩|⟨s,hs⟩
  · have hEq : a=2*s := by omega
    rw [hEq]
    exact even_diagonal_left127 (k:=s) (b:=b) (by omega) hb
  · have hEq : b=2*s := by omega
    rw [hEq]
    have h0 := swap_grid127 (even_diagonal_left127 (k:=s) (b:=a) (by omega) ha)
    have hL : L (2*s) a=L a (2*s) := by unfold L; omega
    have hR : expected (2*s) a (L (2*s) a)=expected a (2*s) (L a (2*s)) := by
      unfold expected
      rw [hL,Nat.mul_comm (2*s) a,Nat.add_comm (2*s) a]
    rw [hR,hL] at h0
    exact h0

/-- Fully certified early-row hit, including the short formats at the
same critical rank. Projection reselects the smaller coordinate grid. -/
def EarlyEvenDiagonalHit127 (a b c : Nat) : Prop :=
  (Even a ∨ Even b) ∧ c ≤ L a b ∧ expected a b c = expected a b (L a b)

theorem early_even_diagonal_grid127 {a b c : Nat} (h : Strict a b c)
    (hit : EarlyEvenDiagonalHit127 a b c) : Goal a b c := by
  apply grid_on_smaller_critical_plateau hit.2.1 hit.2.2
  obtain ⟨x,y,z,hg⟩ := even_diagonal_grid127 h.first (h.first.trans h.ordered₁) hit.1
  exact ⟨fun t i => ((x t i).val : ℂ), fun t j => ((y t j).val : ℂ),
    fun t k => ((z t k).val : ℂ), hg⟩

/-- Keep the original cap before excluding a discharged diagonal hit.
Points cannot become newly open below a removed equal-rank point. -/
def afterEvenDiagonal127 (P : Scope) : Scope :=
  fun a b c => P a b c ∧ Cap P a b c ∧ ¬ EarlyEvenDiagonalHit127 a b c

theorem all_after_even_diagonal127 {P : Scope} :
    All P ↔ All (afterEvenDiagonal127 P) := by
  constructor
  · intro h a b c hs hp
    exact h a b c hs hp.1
  · intro h
    apply all_iff_ends.mpr
    intro a b c hs hp hc
    by_cases hit : EarlyEvenDiagonalHit127 a b c
    · exact early_even_diagonal_grid127 hs hit
    · exact h a b c hs ⟨hp,hc,hit⟩

#print axioms even_diagonal_left127
#print axioms even_diagonal_grid127
#print axioms early_even_diagonal_grid127
#print axioms all_after_even_diagonal127
end RectangularH3.Backwards107
```


### RECT-H3-External-Kit.tar.gz!/EARLY-GAP/src/EarlyActualEndpoint.lean @ ca9ece560e2d774625be12b8a9508b658dd61c55

モジュール: `EarlyActualEndpoint`。復元先: `src/EarlyActualEndpoint.lean`。SHA-256: `9f90efab5230f2e43304e7dfb16877ff13627ae1b88c25cba17490fbb300485c`。

```lean
import EarlyDiagonal127
namespace RectangularH3.Backwards107

/-- A witness beyond the upper terminal plateau, with actual Strict input. -/
theorem early_example_14_65_77 : GridSpan 14 65 77 (expected 14 65 77) := by
  apply early_even_diagonal_grid127
  · exact ⟨by decide,by decide,by decide,by decide⟩
  · exact ⟨Or.inl ⟨7,by decide⟩,by decide,by decide⟩

theorem early_example_off_terminal : L 14 65 < deficit 14 65 77 := by decide

/-- Use the original Cap predicate, before eliminating hit formats. -/
theorem child_after_even_diagonal_actual : All child ↔ All (afterEvenDiagonal127 child) :=
  all_after_even_diagonal127

#print axioms early_example_14_65_77
#print axioms child_after_even_diagonal_actual
end RectangularH3.Backwards107
```
