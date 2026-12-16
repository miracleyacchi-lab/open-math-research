# Remaining small heads in the compressed long-axis unpadded theorem

This companion to FourCompressed28.md removes its threshold q≥20
from the long-axis unpadded pencil gate. It combines general rank
geometry with exact fixed-size local certificates and three tiny
arithmetic checks. It is not Lean, and does not bypass the initial
pencil inequalities.

Keep q=3s+2, t=4s+3 and consider only the exceptional parity/slack
case c≡1 mod 3 and 3r−cq=1 with r the true ceiling. If a≥t the
uncompressed argument applies. As in FourCompressed28.md,
c≥L+3 implies b≥t and b≥2q−4(a−q)−1. Put D=t−a>0.
For even D the preceding chart's compressed head overhead e is 0
when D/2 is even, else 2. For odd D it is 3 when (D−1)/2 is even,
else 5. The compressed condition is L+4δ≥3(2D+e).

For q=5 (t=7) the entire head has five or six distinct row
coordinates, with D=2 or D=1. Fixed matrices reproduce the 46-by-48
and 65-by-68 projected ranks in FourSmallCert28.py. Their head
overheads are e=2 and e=3, respectively. For q=8,t=11,D=3, use
the whole 8-row head with the 127-by-128 certificate and e=1.
All three certificates have actual integer rank-one factors and
compute the head quotient by each cell's actual owner moments.
Their nonsingularity over C follows from nonzero minors mod 101.

The external column proof of FourCompressed applies except when
t=7,D=2 and there are only three singleton rows. For that chart
the singleton nodes are 0,1,2 and double nodes are (3,4),(5,6).
There are thirteen scalar deficits per exterior column. With three
products, leave one residual annihilator by choosing either:
- pair the two double rows (one product), and use the original
  three-singleton strip (two products), leaving ℓ_(0,1,2); or
- group one double row with two singleton rows (two products as
  in FourCompressed), and use one product for the other double
  and remaining singleton, leaving their cubic annihilator.

In the second case the surviving scalar is the difference of the
two cell evaluations under their common annihilator. An extra
x vector with pairwise different weights on the five rows gives
nonzero coefficients in this quotient. In the first case the
three-singleton projection has left null all ones; positive
distinct weights give nonzero coefficient. Choose the ordinal
leftover annihilators ℓ_(0,1,2),ℓ_(0,3,4),ℓ_(1,3,4),ℓ_(2,5,6)
for groups of four columns. They are independent, determinant 82
mod 101 at the given moment nodes. One genuine product using this
x vector and y supported on the group of columns supplies the
last scalar in each, exactly ceil(13(b−7)/4) strip products in total.
The head and this form condition hold simultaneously at those
same nodes. Smaller final groups use subsets of the four forms.

## Exact small arithmetic

Here are the applicable D lists, the closed-form thresholds
H=3(2D+e) in their order, and L_min from
b≥max(a,t,2q−4(a−q)−1). In each list a=t−D.

| q | D | H | L_min |
|---|---|---|---|
| 5 | 1,2 | 15,18 | 11,12 |
| 8 | 1,2,3 | 15,18,21 | 19,18,21 |
| 11 | 1,2,3,4 | 15,18,33,24 | 27,26,27,30 |
| 14 | 1,2,3,4,5 | 15,18,33,24,39 | 35,34,33,36,39 |
| 17 | 1,2,3,4,5,6 | 15,18,33,24,39,42 | 43,42,41,42,45,48 |

It therefore suffices to check (q,a)=(5,5),(5,6),(11,12) with b below
11,11,23 respectively (a slightly enlarged tail range for q=5,a=5).
For each such b the critical-rank inequality gives the strict upper
bound q(L+c)<3ab+4, so the integer c range is bounded as well.
The deterministic loop in FourSmallCert28.py checks the full exact
tail, including all integer ceilings, c≥L+3, c≡1 mod3, δ≥0 and
3r−cq=1. It encounters precisely three admissible entries:

| q | a | b | c | r | δ | needed | L+4δ |
|---|---|---|---|---|---|---|---|
| 5 | 6 | 10 | 22 | 37 | 1 | 15 | 18 |
| 11 | 12 | 18 | 31 | 114 | 2 | 33 | 36 |
| 11 | 12 | 22 | 40 | 147 | 1 | 33 | 36 |

For (5,5), b=11—not in the listed check—has L=14<18; no larger b
threshold shortcut alone is needed if one uses the following formula.
With a=q, δ=q(L+c−3b)+1, so δ≥1 since q≥5 and δ≥0.
Thus b≥11 gives L+4δ≥18 exactly as required. All three small head
arguments join with the high theorem, so the paper unpadded gate
for q≡2 and c≥L+3 has no lower-q exception.
