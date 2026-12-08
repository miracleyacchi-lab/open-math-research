# Full normal-chart theorem → original square tangent: exact bridge and missing hypotheses

2026-12-08. Scope comparison by `/root/uniform_proof`; no new tests or
repository changes. **The current theorems do not imply feasibility for
all square formats.** They do give the conditional bridges below, with
actual shared factors retained. References `[N]`–`[C]` are hash-pinned
at the end.

## 1. What the new normal theorem supplies

For generic **fixed** pairs in `A_d⊗B_b`, `b=k+w`, `d=p+q`,
`t=dw−q`, and generic fixed `y_*`, `[N, §§1–5]` proves

\[
\dim\overline{\operatorname{im}\Psi}=\min(kw,pq),
\qquad w\le q\le w(w-1).
\]

Thus `kw≥pq` is a sufficient dominance gate **inside this proved range**.
Independent variables `Y_1,…,Y_f` give product dominance with the same
fixed pairs and `y_*`; the shared-factor quantifier is already proved.
The range `1≤q<w` was already exact in `[S, Root-specific chart]`.
For `q≥w(w−1)`, the bound `I≥w min(k,p(w−1))` and exact source rank
when `k≤p(w−1)` were already in `[O, §9 (10), §10 (12)]`; this is
not new coverage to count again. These source-rank statements alone
do not give dominance if `kw<pq`.

## 2. A proved composition route, with its premises

In the actual marked/free-column theorem `[D, Composition with ANY
exact marked-only threshold theorem]`, let `f_d` denote the corank of
`t` full tangents and `E` first-only arms. Take `dim A=d`, `dim B=b`,
`dim C=c_0=t+f≥t` and

\[
t=(d-1)(b-1)+1-h_0\ge d,\quad 1\le h_0<d,\quad
n=db-t=dk+q,\quad w=b-k,\quad p=d-q,
\quad k\ge1,\ w\ge2,\ 0<q<d.
\]

Besides a dominant normal chart, it assumes the **actual marked-only
corank is exact at both** `floor(t h_0/d)` and `ceil(t h_0/d)` probes.
Under those hypotheses (or the separately treated zero-remainder
cases), the established conclusion is

\[
f_d(b,c_0,t,E)
=[t h_0+n(c_0-t)-dE]_+
=[dbc_0-t(d+b+c_0-2)-dE]_+.\tag{1}
\]

The new theorem replaces the old dominance gate here. It does not
remove either marked-only threshold premise or `c_0≥t`. The proof
uses independent marked `C` columns and a separate `q`-normal for each
free column; product dominance then meets its specific Vandermonde
mixing minor. That mixing step is proved in `[D]`, not inferred from
dimensions.

To obtain a square witness, split `A=⊕_g A_g`, `dim A_g=d_g`, assign
`t_g` own labels to group `g`, and require `Σd_g=a`, `Σt_g=r`, where

\[
r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\quad H=m^2-r,\quad L=2m-2.
\]

If the actual local theorem (1), or another proved local theorem,
applies with `b=c_0=m`, `E_g=r−t_g`, and gives

\[
f_{d_g}(m,m,t_g,r-t_g)=[d_gH-Lt_g]_+=0
\quad\text{for every }g,\tag{2}
\]

then the original tangent is full. Each local minor is nonzero on its
actual data space; its pullback to the one global factor space is
nonzero. The product of finitely many such minors gives the same
shared `y_i,z_i` for all groups. This is the established common-open
bridge `[D, Original-rank bridge]`.

**The obstruction to applying this route is concrete.** In its
unshifted `1≤h_0<d` form, for square width `m≥4` and `d≥3`,

\[
t\ge(d-1)(m-2)+1>m,
\]

so the needed independent marked-column premise `t≤c_0=m` fails.
The inherited restriction/carry variants do not abolish that premise.
For example, the new chart `w=3,q=5,p=3,k=5` has `d=b=8,t=19`;
its 15-dimensional normal-map differential does not provide 19
independent marked columns in an 8-dimensional `C`. A general
dependent-marked-column composition theorem, retaining the actual
coupled long-arm equations when `t>m`, is still required. Even where
a local theorem applies, the integer choices in (2) must be proved
feasible; the global sum `Lr≥aH` does not imply all local gates.

## 3. Two exact alternative bridge obligations

**Actual scalar determinant.** Let `R=span(y_i⊗z_i)`,
`V̄=(B⊗C)/R`, and let `V_i⊂V̄` be the image of
`B⊗z_i+y_i⊗C`. Work on the nonempty open set of generic long pairs
where the `r` radial products are independent: `dim R=r`, hence
`dim V̄=H`. For selected subspaces define the actual linear map

\[
C_{x,U}:\bigoplus_i U_i\longrightarrow A\otimes\overline V,
\qquad (u_i)_i\longmapsto\sum_i x_i\otimes u_i.
\]

When `Σdim U_i=aH`, its domain and codomain both have dimension `aH`.
For these fixed generic long pairs, the left side below means existence
of scalar first factors giving full tangent. Then `[Q, §§1,3–5]`
gives the exact equivalence

\[
\text{original tangent full}
\iff \exists U_i\subset V_i,\ \sum_i\dim U_i=aH,
\ \exists x_i:\det\!\left(C_{x,U}\right)\ne0.
\tag{3}
\]

Equivalently `Hom_Q(M,N_x)=0` for the actual inclusion star, or the
specific weight `σ(0)=−a, σ(i)=1` belongs to its actual orbit
semigroup. The new normal theorem has not identified these `U_i` or
this determinant with its independent variables `Y_j`; that is a
missing geometric identification, not another numerical dimension
inequality. Even the stronger semistability inequalities
`Σdim(U_i∩Z)≤a dim Z` only give some multiple of `σ`, not the scalar
determinant. Unrestricted label-count cuts are already feasible and
are not sufficient `[Q, §§2,5]`.

**Actual forest transfer.** A separate proved sufficient route is
`[F, Actual forest donor theorem]`: `a=3G+2D`, `G,D≥1`, `3|m`,
`m≥a`, receivers with counts `m+v_g`,
`max(1,ceil((m(m+2)−3r)/(2m)))≤v_g≤floor(m/6)`, and demands
`w_g=max(0,ceil((3H−2(m−1)(m+v_g))/2))`, and fixed donors
`2≤t_i≤m`, with total count `r`. Let `c_i=(m−1)t_i−H≥0` and use
the exact cluster optimizer `[C, §§2–5]` to obtain `P_i*` and the
exhibited partition's one-color capacity `M_i*`. Then

\[
\sum_g w_g\le\sum_iP_i^*,\qquad
\max_g w_g\le\sum_iM_i^*\tag{4}
\]

plus the retained receiver/count conditions imply the original tangent
witness. For nonconcentrated demands `max w_g≤(Σw_g)/2`, the second
gate is automatic, and the first is exact for cluster existence at
those fixed counts. The counts and receiver choices are not proved
feasible for every `a,m`. This forest bridge uses its own proved
tagged receivers; the new normal theorem is not yet an input to it.
To create a new receiver from it, one must prove that its actual
conormal is injected by the specific cross evaluations
`F↦(F(u_e,y_i,z_j),F(u_e,y_j,z_i))_{e=(i,j)}` with the forest's
shared labels and edge vectors. The normal-map image dimension does
not by itself establish that injection.

## Fixed dependencies and theorem locations

All paths below are relative to `/workspace/scratch/811277683bbe/`.

| Ref. | File and relevant sections | SHA256 |
|---|---|---|
| N | `continuation_normal/PROOF.md`, §§1–5 | `84bf156d72afd622eafe57040324d81e8e5ac1eb078d2ff80b09233ae9c3dbd8` |
| O | `normal_chart_agent/PROOF.md`, §§6,9–11; identical to published `optimal-pooling-and-normal-charts/normal/PROOF.md` | `a91ceb758f2faa782736148dac3189eafb0d224014526521538171a7a9d1a889` |
| S | `research/Friedland/Research/2026-12-08/shared-normal-chart/PROOF.md`, Root-specific chart; Conditional composition | `1b1b5b01762004ce3a53eb0203ff0ebc035731b32055a6a1223a2b108b0d617a` |
| D | `research/Friedland/Research/2026-12-08/optimal-pooling-and-normal-charts/normal/sources/DENSE_NORMAL_PLANE.md`, Composition; Original-rank bridge | `948fa777e23f76c4a98f67f003bb9becf142b4d3e7f178292871e15f7d7268a2` |
| Q | `uniform_proof/PROOF.md`, §§1–5; identical to published `optimal-pooling-and-normal-charts/cuts/PROOF.md` | `049a4b259e7aa9548d5f87cfc4d89e7a63c487a5d4c88982c67cc7d09e89baf2` |
| F | `continuation_allocation/sources/FOREST_COLLISION_TRANSFER.md`, Actual forest donor theorem; Slack obstruction; frozen commit `39dc908de1d23f08c059553cccf172e05e1c4dc0` | `2cd21ef4e33d1d6263e2fd2258b318284f3cbac038ac85a43afccc3e693100e9` |
| C | `continuation_allocation/FOREST_CLUSTER_CAPACITY.md`, §§2–6 | `9c0ec8eb9bb2cde95c0c24098e76d8632302b0d0d548d30bdd004cc9e65982f6` |

The sufficient routes (2)–(4) are genuine original-tensor statements
under their hypotheses. Neither a dependent-column extension nor
all-format allocation follows from the current normal-chart theorem;
those are the precise remaining bridges.
