# Exact raw-expected comparison in audited arbitrary-order marked rank gates

2027-01-01 JST. Pure algebraic consequence of independently accepted actual high-scalar and free-slot rank formulas, not a new rank witness or numerical computation. Purpose: explicit candidate conditions distinguishing true marked defects, expected rank, and unsupported cases. Applies arbitrary rectangular formats and all physical auxiliary directions. 

## 1. Notation and raw expected parameter rank

Choose primary factor width c>=1, core dimensions d_1,...,d_k>=1 (k>=1), P=prod d_j, G=sum(d_j−1). t ordinary full tangent labels, w primary-axis auxiliary labels, a_j actual other-direction auxiliary labels. Put n=t+w, r=(P−n)_+, p_j=min(d_j,r). Universal raw parameter/ambient upper:
  min(cP, t(c+G)+cw+Σ_j d_j a_j).
For n>=P, audited common radial rank is full, hence actual and raw ambient full (no defect). Otherwise n<P, r=P−n, raw expected corank
  E_raw=(c r−t G−Σ_j d_j a_j)_+.
Define defect=raw expected rank minus actual rank=actual corank−E_raw; cannot be negative.

## 2. Exact high-scalar classification

Audited actual theorem in source SHA7274eb9905416b278b5b1a918f7e1772b013428215e8514abdef414599abdb74 (independent audit SHA55aa1445e3d647745d3d5416b1ef531d5931b3b32745298462887b92a9fa9f20) applies when r<=G and gives exact actual corank
  E=(r(c−t)_+−Σ_j p_j a_j)_+.
If t>=c, E=0, raw E_raw=0 because c r<=t r<=t G, so no defect.
For t<c, set
  X=r(c−t)−Σ_j p_j a_j,
  L=t(G−r)+Σ_j (d_j−r)_+ a_j >=0.
Then algebra
  c r−tG−Σ d_j a_j
    = X−t(G−r)−Σ(d_j−p_j)a_j = X−L
and E=X_+. Therefore exact defect
  X_+−(X−L)_+ = min(X_+,L).
This elementary identity follows by X<=0 (both zero), 0<X<=L (difference X), X>L (difference L). 
Hence precise high-scalar true marked defect iff X>0 AND L>0. If X<=0 actual ambient full. If L=0 actual raw expected rank. L=0 iff every contributing nonnegative piece zero: t=0 or r=G AND every occupied other-axis aux direction has d_j<=r. In particular if r<G and t>0, any nonfilled actual high-scalar profile is genuinely defective relative to raw parameter expectation. These are exact statements ONLY within audited high-scalar predicate, not inferred from failed partition.

## 3. Exact free-slot classification (arbitrary r)

Audited actual free-slot theorem source SHA5f819420ff4763b08d10a8c503c26005283bdd4b305a718afd5876dbf579151e (same independent audit) applies t<=c and Σ a_j<=c−t, no restriction r. It gives exact corank
  E=t(r−G)_+ +(c−t)r−Σ_j p_j a_j >=0.
Set L=t(G−r)_+ +Σ_j(d_j−r)_+ a_j. 
Then E−(c r−tG−Σ d_j a_j) = L, by identity (r−G)_+−r+G=(G−r)_+. Thus raw corank=(E−L)_+ and exact defect=min(E,L). Same threshold: true marked defect iff E>0 and L>0; E=0 actual full; L=0 actual raw expected.
If r>G then G>=d_j−1 for every j, integer r>=G+1>=d_j. Hence L=0. Thus free-slot region with r>G is UNCONDITIONALLY raw expected rank. (Full physical proof is the audited source; this conclusion only comparison.) At r=G caps may remain if some d_j=G+1, e.g. only one nonunit core axis; retain general L. Overlap with high-scalar formula agrees because when r<=G, q=0 and t<=c, free-slot E equals X>=0 under enough-free-slot constraint. 
If neither gate applies, these formulas do not assert either defect or nondefect. Other accepted exact leaves/upper/lower certificates may still decide; failure of gate not a mathematical exception.

## 4. Ordinary unbalanced region as exact consequence (known overlap)

For no auxiliary labels (w=0,a_j=0), n=t. When t>=P−G and t<P, r=P−t<=G: audited high-scalar gives exact ordinary secant rank
  cP−(P−t)(c−t)_+.
For t<c the formula simplifies to t(P+c−t), the matrix flattening bound. Raw expected uses t(c+G). The true defect classification in high-scalar region is precisely when 
  P−G < t < min(P,c),
with t>0 implicit (P−G>=1 because P>=1+G). At threshold t=P−G no raw defect; t>=min(P,c) full. If c=P−G or c=P−G+1 there are no integer high-scalar defective ranks between threshold and c. This does not rule out any outside-range exception by itself. 
If c>=P−G, generic ordinary rank exactly min(c,P): at that rank formula gives full since high threshold met; at any smaller t the primary matrix flattening rank of sum of t pure tensors at most t<min(c,P), so cannot fill (or dominate generic full-rank matrix flattening). This is known unbalanced region classification, not counted as new AOP closure. 
The formulas and caps expose actual known-marked-defect vs open-scope distinctions without any assumption of generic independent owner tangent spaces. No H3/Lean, no recalculation of accepted source ranks, no parameter sweep.

