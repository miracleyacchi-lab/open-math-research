# Shared C2 residue pooling, perfect anchor growth, and C3 packets

2026-12-08. Work over C. These are actual partial-tangent lemmas for the
residue continuation after commit749380d. The finite bases below are
exact certificates for explicitly specified constant systems. Uniformity
comes from the proved decompositions and common-factor open arguments,
not from extrapolating a scan. No literature-priority claim is made.

## 1. Definitions and fixed third-factor patterns

A has dimension3. A full mark `(x,y,z)` contributes the three arms
`A tensor y tensor z`, `x tensor B tensor z`, `x tensor y tensor C`.
A C-only pair `(x,y)` contributes `x tensor y tensor C`; a B-only pair
`(x,z)` contributes `x tensor B tensor z`. An A-only probe `(y,z)`
contributes `A tensor y tensor z`.

For three marks in a C2 packet, fix their third factors as
`c0,c1,c0+c1`. For three marks in a C3 packet, fix a basis. All
first factors and second factors remain independent actual variables.
When several conditions share these variables, we prove their minors
nonzero on the same affine parameter space and multiply them there.

## 2. Pooling three C2 packets with the shared pair list retained

**Lemma P.** Let `s in {1,2}`, `n>=3`, and

\[
b\ge2n+s+1,\quad H=b-(2n+s+1),\quad t=3n+s.
\]

Take `dim C=6`, split into three C2 packets. Put three full marks
in each packet, with the fixed patterns above, for nine full marks
in total. The other `t-9` actual pairs contribute C-only arms.
Then the generic own/partial conormal has dimension

\[
D=3s+9H,
\tag{1}
\]

and its corank after E actual A-only probes is `[D-3E]+` for every
`E>=0`. Thus `s+3H` probes fill all three packets together.

### Exact finite bases

For `n=3,H=0`, the two systems are:

| s | dimensions (A,B,C) | full marks | extra C-only pairs | A probes | final rank |
|---|---|---:|---:|---:|---:|
| 1 | (3,8,6) | 9 | 1 | 1 | 144 |
| 2 | (3,9,6) | 9 | 2 | 2 | 162 |

`verify_pooling_bases.py` generates and saves one fixed integer tuple
per system, with the prescribed C2 patterns. It includes all three
full tangent arms, including the two redundant directions per mark.
`results/` contains the actual factors, raw-column digest, independent
column indices and nonzero full-minor residues. The same integer tuple
is used in both fields. The ranks and final minor residues are:

| s | ranks after E=0,...,s | determinant mod1009 | determinant mod1013 |
|---|---|---:|---:|
| 1 | 141,144 | 1003 | 542 |
| 2 | 156,159,162 | 934 | 50 |

A nonzero integer minor modulo a prime is nonzero over C. This proves
the two finite existence statements. A separate scalar reconstruction
in the literature audit verifies both mod1009 minors without importing
this verifier or using NumPy. No resampling was performed.

### Uniform growth of the second factor

For general n,H, split

\[
B=B_0\oplus\bigoplus_{j=1}^{n-3}U_j
\oplus\bigoplus_{k=1}^H\mathbb C u_k,
\quad\dim B_0=7+s,\quad\dim U_j=2.
\tag{2}
\]

Place the nine full marks and s of the C-only pairs in B0. Allocate
three of the other C-only pairs to each Uj. Their total is
`s+3(n-3)=t-9`, as required. No marked second factor is supported on
the last H lines.

On B0 use the finite base and its s probes. On a fixed Uj and a
fixed C2 packet, the system consists of the three packet marks'
actual B arms and the three new pairs' C arms. This is the retained
perfect 3x2x2 cross system with three pairs of each kind. The explicit
integer certificate has determinant-1 in the preceding continuation.
All three C2 conditions for the same Uj use the SAME three new
pair variables. Each projection onto the variables of one cross
system is surjective. Hence their three nonzero minors coexist.
The finite base and all growth systems similarly use the same nine
own first factors; their opens intersect on that shared space.

On a dummy line Cu_k, each C2 packet receives exactly its three
own B-arm vectors `x_i tensor z_i`. Their first vectors may be
specialized to a basis. A conormal is then

\[
\begin{pmatrix}0&a\\b&0\\c&-c\end{pmatrix}.
\]

One A probe at `z=c0+2c1` evaluates it to `(2a,b,-c)` and kills
it. This rank-open is nonempty for the same fixed C pattern and
generic own first factors. Three probes, one supported in each C2
packet, therefore fill each dummy line. All probes used in this
construction have actual supported second and third factors.

The factor splitting makes the selected columns supported in their
respective B summands. They fill all of `A tensor B tensor C` with
`s+3H` probes. The universal dimension lower bound is

\[
18b-9(b+7)-6(3n+s-9)=3s+9H.                       \tag{3}
\]

The full witness and equality of this bound with three times the
probe count prove the generic dimension and independence of all
probe rows on the own conormal. Every prefix is therefore exact,
and additional probes can be padded. This proves Lemma P.

## 3. Perfect growth systems for the 4/5-mark anchors

Fix `s in {1,2}`, `tau=3+s`, and

\[
c_A\in\{s+2,s+3,s+4\}.
\]

The tau own third vectors have a fixed pattern: if `c_A=tau-1`,
use its basis and the all-ones vector; if `c_A>=tau`, use the first
tau basis vectors. These are the generic projective-frame or
independent-list configurations up to GL(C) and nonzero label scaling.

The following two perfect cross systems are established by the twelve
constant certificates indexed in `GROWTH_ACCEPTED_INDEX.json`.

| Kind | dim B | C-only pairs | B-only pairs | A probes |
|---|---:|---:|---:|---:|
| joint n/b growth | 6 | 9 | tau | `3c_A-6-2s` |
| dummy b growth | 3 | 0 | tau | `3c_A-3-s` |

In each case the B-only pairs use the SAME fixed tau-vector third
pattern described above. The first factors are free. The raw column
matrix, with the listed probes, is square of order respectively
`18c_A` or `9c_A`. Every accepted matrix has a nonzero determinant
mod1009 and mod1013, with one fixed integer configuration for both
fields. Thus the full span and every column prefix hold over C.

The joint growth increases an anchor with tau full marks by six
second-factor dimensions and nine extra C-only pairs. Its conormal
dimension-count increment is

\[
18c_A-6\tau-9c_A
=3(3c_A-6-2s).
\tag{4}
\]

The dummy growth increases only the second-factor dimension by three;
its increment is

\[
9c_A-3\tau=3(3c_A-3-s).                            \tag{5}
\]

To attach either growth, keep the own second factors supported in
the old B summand. Their B-arm directions supply the tau B-only pairs
on the new summand. Allocate the nine new C-only pairs to the joint
growth summand, or none to a dummy summand. Every selected column is
supported in the claimed summand. Base and growth nonzero minors are
polynomials on the same actual own first/third factors and the free
other factors. Their projections onto each local set are surjective,
and their nonzero product gives one common actual tuple.

Consequently the growth blocks can be filled before the residual
anchor. Their dimensions and probe counts are perfect. If the anchor
base has exact rank at both floor(D/3) and ceil(D/3), putting its
probes last preserves exactness at every E for the grown anchor.

### Retained failure and explicit correction

The initial dummy certificate `(s,c_A)=(2,4)` has rank35/36 in both
fields. Its last A probe has C factor `(15,15,15,15)`, proportional
to the last B-only pair's `(1,1,1,1)`. Those two arm spaces share
the nonzero tensor `x_last tensor y_probe tensor z_last`, forcing
a column dependence in this perfect matrix.

`repair_dummy_frame_collision.py` changes just that probe's first
C coordinate from15 to16. This produces full rank36 and determinant
96 mod1009, 474 mod1013. There are no random calls or retry loop in
the correction. The initial factors, zero determinants and rank35
records remain in `growth_results/`; the corrected tuple is in
`growth_repairs/`. No generic defect is inferred from that special
collision. The accepted index selects eleven initial shapes and this
one corrected shape.

## 4. A C3 packet for every residue, without rounding loss

**Lemma T.** Let `s in {1,2}`, `n>=1`, `b>=2n+3`. Take three full
marks in C3 with their third factors an ordered basis, and `3n+s-3`
other actual C-only pairs. The generic conormal dimension is

\[
3(2b-3n-s-1),                                      \tag{6}
\]

and every E probes achieve its positive part after subtracting3E.

Write `H=b-(2n+3)` and split B into a base B3, `n-1` ordinary B2
summands, one distinguished B2, and H lines. Put the three full
marks on B3. Allocate three C-only pairs to each ordinary B2 and
s pairs to the distinguished B2. This uses exactly `3n+s-3` pairs.

The base is the retained 3x3x3 three-full-mark system, killed by two
A probes. Each ordinary B2 is the retained 3x2x3 cross system with
three pairs of each kind, killed by one probe. The distinguished B2
uses the known perfect AOP predicates

\[
T(2,1,2;0;3,3,1)\quad(s=1),\qquad
T(2,1,2;0;2,3,2)\quad(s=2).
\tag{7}
\]

Here T uses projective dimensions and arm counts in factor order;
these assertions are true by the complete list in AOP Proposition3.17.
They require respectively3 and2 A probes, namely `4-s`. The three
own B-only pairs can have their first and third factors fixed to
coordinate bases: both lists are independent, so GL(A)xGL(C)
transports the generic open to that fixed pattern. The other factors
remain free. On each dummy line a zero-diagonal 3x3 conormal is
killed by two actual probes at third vectors `(1,1,1),(1,2,3)`.

All shared first-factor opens coexist as above. Total probe count is

\[
2+(n-1)+(4-s)+2H=2b-3n-s-1.
\tag{8}
\]

The lower bound
`9b-3(b+4)-3(3n+s-3)` is three times (8). Perfect filling therefore
gives exactness for every probe prefix, proving Lemma T.

## 5. Free C3 columns

For a free third-factor block C3, all `t=3n+s` marked pairs supply
C-only arms. If `E=3b-t>=3` and `t>=3`, the retained F061 theorem,
after taking B as its common factor and the other two dimensions
both3, gives rank

\[
\min(9b,3t+3E)=9b.
\]

The A-only probes and C-only pairs are its two independently generic
actual pair families. Thus this condition is a nonempty open in the
same marked-pair space; it can be combined with the other blocks.
Its probe count is perfect, so every prefix is exact. In the final
residue theorem b>=2n+s+2 and n>=2 guarantee the inequalities used
here. No theorem for arbitrary prescribed nongeneric pair lists is
being asserted.

## 6. Scope and dependencies

The final residue receiver theorem additionally needs the 54 finite
anchor bases and their explicit growth reduction in the companion
`ANCHOR_UNIFORM_PROOF.md`. This note alone is not an all-format
Friedland proof. Generic dimension formulas are applications of actual
partial-secant constructions; no new-to-literature priority is claimed.

Retained sources:

- Abo, Ottaviani, Peterson, *Induction for secant varieties of Segre
  varieties*, Trans. AMS361 (2009),767–792, arXiv:math/0607191,
  Definition3.2, Theorems3.4–3.5, Proposition3.17.
- `Friedland/F061_BALANCED_TWO_ARM.md`, exact generic two-arm theorem.
- Previous `dependent-receivers-and-staircase-packets/controls/cross/PROOF.md`,
  literal 3x2x2 and 3x2x3 bases, and `dependent/PROOF.md`, Lemma2.

The raw finite verifiers, initial failures, explicit repairs, indices,
source hashes and independent checks accompany the proof. No geometric
Lean verification or official submission is included.
